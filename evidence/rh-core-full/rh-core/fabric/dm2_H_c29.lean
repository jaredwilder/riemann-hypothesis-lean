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
namespace RB2_H_c29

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

theorem pt0 : ((-9832813567/10000000000) ≤ Real.cos (6809/2048) ∧ Real.cos (6809/2048) ≤ (-4916406783/5000000000)) ∧ ((-1820927611/10000000000) ≤ Real.sin (6809/2048) ∧ Real.sin (6809/2048) ≤ (-182092761/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2218083539/2500000000) ≤ Real.cos (1363/512) ∧ Real.cos (1363/512) ≤ (-1774466831/2000000000)) ∧ ((2306603923/5000000000) ≤ Real.sin (1363/512) ∧ Real.sin (1363/512) ≤ (4613207847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9335158779/10000000000) ≤ Real.cos (751/2048) ∧ Real.cos (751/2048) ≤ (466757939/500000000)) ∧ ((358536059/1000000000) ≤ Real.sin (751/2048) ∧ Real.sin (751/2048) ≤ (3585360591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9564032519/10000000000) ≤ Real.cos (12261/2048) ∧ Real.cos (12261/2048) ≤ (239100813/250000000)) ∧ ((-2920493447/10000000000) ≤ Real.sin (12261/2048) ∧ Real.sin (12261/2048) ≤ (-1460246723/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1333772767/5000000000) ≤ Real.cos (1885/1024) ∧ Real.cos (1885/1024) ≤ (-2667545533/10000000000)) ∧ ((9637644983/10000000000) ≤ Real.sin (1885/1024) ∧ Real.sin (1885/1024) ≤ (1204705623/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8526219381/10000000000) ≤ Real.cos (945/256) ∧ Real.cos (945/256) ≤ (-426310969/500000000)) ∧ ((-5225283063/10000000000) ≤ Real.sin (945/256) ∧ Real.sin (945/256) ≤ (-2612641531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5743662673/10000000000) ≤ Real.cos (1363/256) ∧ Real.cos (1363/256) ≤ (2871831337/5000000000)) ∧ ((-8185984309/10000000000) ≤ Real.sin (1363/256) ∧ Real.sin (1363/256) ≤ (-2046496077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-993646617/1000000000) ≤ Real.cos (6203/2048) ∧ Real.cos (6203/2048) ≤ (-9936466169/10000000000)) ∧ ((22509021/200000000) ≤ Real.sin (6203/2048) ∧ Real.sin (6203/2048) ≤ (1125451051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-5431677857/10000000000) ≤ Real.cos (8475/2048) ∧ Real.cos (8475/2048) ≤ (-169739933/312500000)) ∧ ((-8396241759/10000000000) ≤ Real.sin (8475/2048) ∧ Real.sin (8475/2048) ≤ (-4198120879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((547236647/1250000000) ≤ Real.cos (10579/2048) ∧ Real.cos (10579/2048) ≤ (4377893177/10000000000)) ∧ ((-280961747/312500000) ≤ Real.sin (10579/2048) ∧ Real.sin (10579/2048) ≤ (-8990775903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9870490307/10000000000) ≤ Real.cos (6269/1024) ∧ Real.cos (6269/1024) ≤ (2467622577/2500000000)) ∧ ((-802094303/5000000000) ≤ Real.sin (6269/1024) ∧ Real.sin (6269/1024) ≤ (-320837721/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((7429037887/10000000000) ≤ Real.cos (751/1024) ∧ Real.cos (751/1024) ≤ (116078717/156250000)) ∧ ((3346991039/5000000000) ≤ Real.sin (751/1024) ∧ Real.sin (751/1024) ≤ (6693982079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-14670689/5000000000) ≤ Real.cos (3223/2048) ∧ Real.cos (3223/2048) ≤ (-29341377/10000000000)) ∧ ((4999978477/5000000000) ≤ Real.sin (3223/2048) ∧ Real.sin (3223/2048) ≤ (1999991391/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1785384723/2500000000) ≤ Real.cos (2423/1024) ∧ Real.cos (2423/1024) ≤ (-7141538891/10000000000)) ∧ ((6999887303/10000000000) ≤ Real.sin (2423/1024) ∧ Real.sin (2423/1024) ≤ (874985913/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 71 128 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 70 128 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9996526407/10000000000) ≤ Real.cos (1595/512) ∧ Real.cos (1595/512) ≤ (-4998263203/5000000000)) ∧ ((52710453/2000000000) ≤ Real.sin (1595/512) ∧ Real.sin (1595/512) ≤ (131776133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 71 128 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 70 128 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-7743763383/10000000000) ≤ Real.cos (7837/2048) ∧ Real.cos (7837/2048) ≤ (-3871881691/5000000000)) ∧ ((-1265450571/2000000000) ≤ Real.sin (7837/2048) ∧ Real.sin (7837/2048) ≤ (-3163626427/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 71 128 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 70 128 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-519827603/2500000000) ≤ Real.cos (4611/1024) ∧ Real.cos (4611/1024) ≤ (-2079310411/10000000000)) ∧ ((-78251479/80000000) ≤ Real.sin (4611/1024) ∧ Real.sin (4611/1024) ≤ (-4890717437/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (71/128) 71 128 (3099567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (793545/4194304) :=
  rpow_hi 21 (by norm_num) (35/64) 70 128 (793545/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((52684457/125000000) ≤ Real.cos (5271/1024) ∧ Real.cos (5271/1024) ≤ (4214756561/10000000000)) ∧ ((-1813679433/2000000000) ≤ Real.sin (5271/1024) ∧ Real.sin (5271/1024) ≤ (-2267099291/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (71/128) 71 128 (3020609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1547223/8388608) :=
  rpow_hi 22 (by norm_num) (35/64) 70 128 (1547223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((2170152107/2500000000) ≤ Real.cos (2951/512) ∧ Real.cos (2951/512) ≤ (8680608429/10000000000)) ∧ ((-2482289131/5000000000) ≤ Real.sin (2951/512) ∧ Real.sin (2951/512) ≤ (-4964578261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (71/128) 71 128 (2947041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (94379/524288) :=
  rpow_hi 23 (by norm_num) (35/64) 70 128 (94379/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 72 128 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 71 128 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 72 128 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 71 128 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 72 128 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 71 128 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 72 128 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 71 128 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 72 128 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((20:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1592301/8388608) :=
  rpow_hi 20 (by norm_num) (71/128) 71 128 (1592301/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 21 (by norm_num) (9/16) 72 128 (3026713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((21:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (774893/4194304) :=
  rpow_hi 21 (by norm_num) (71/128) 71 128 (774893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((-4460688621/5000000000) ≤ Real.cos (2737/1024) ∧ Real.cos (2737/1024) ≤ (-8921377241/10000000000)) ∧ ((903527047/2000000000) ≤ Real.sin (2737/1024) ∧ Real.sin (2737/1024) ≤ (1129408809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((9285269253/10000000000) ≤ Real.cos (779/2048) ∧ Real.cos (779/2048) ≤ (4642634627/5000000000)) ∧ ((742530131/2000000000) ≤ Real.sin (779/2048) ∧ Real.sin (779/2048) ≤ (116020333/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-9447408083/10000000000) ≤ Real.cos (3559/1024) ∧ Real.cos (3559/1024) ≤ (-4723704041/5000000000)) ∧ ((-409772813/1250000000) ≤ Real.sin (3559/1024) ∧ Real.sin (3559/1024) ≤ (-3278182503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((4807615843/5000000000) ≤ Real.cos (6149/1024) ∧ Real.cos (6149/1024) ≤ (9615231687/10000000000)) ∧ ((-549447709/2000000000) ≤ Real.sin (6149/1024) ∧ Real.sin (6149/1024) ≤ (-171702409/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-712645039/2500000000) ≤ Real.cos (3809/2048) ∧ Real.cos (3809/2048) ≤ (-570116031/2000000000)) ∧ ((1198137831/1250000000) ≤ Real.sin (3809/2048) ∧ Real.sin (3809/2048) ≤ (9585102649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-2104318723/2500000000) ≤ Real.cos (3801/1024) ∧ Real.cos (3801/1024) ≤ (-8417274891/10000000000)) ∧ ((-2699513077/5000000000) ≤ Real.sin (3801/1024) ∧ Real.sin (3801/1024) ≤ (-5399026153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((5922129561/10000000000) ≤ Real.cos (10949/2048) ∧ Real.cos (10949/2048) ≤ (2961064781/5000000000)) ∧ ((-8057814931/10000000000) ≤ Real.sin (10949/2048) ∧ Real.sin (10949/2048) ≤ (-805781493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-1359635751/5000000000) ≤ Real.cos (3781/2048) ∧ Real.cos (3781/2048) ≤ (-2719271501/10000000000)) ∧ ((9623178399/10000000000) ≤ Real.sin (3781/2048) ∧ Real.sin (3781/2048) ≤ (12028973/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((-4980489561/5000000000) ≤ Real.cos (6253/2048) ∧ Real.cos (6253/2048) ≤ (-9960979121/10000000000)) ∧ ((882550249/10000000000) ≤ Real.sin (6253/2048) ∧ Real.sin (6253/2048) ≤ (3530201/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((-5216764173/10000000000) ≤ Real.cos (8527/2048) ∧ Real.cos (8527/2048) ≤ (-1304191043/2500000000)) ∧ ((-8531434321/10000000000) ≤ Real.sin (8527/2048) ∧ Real.sin (8527/2048) ≤ (-106642929/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((1153351363/2500000000) ≤ Real.cos (10633/2048) ∧ Real.cos (10633/2048) ≤ (4613405453/10000000000)) ∧ ((-8872231407/10000000000) ≤ Real.sin (10633/2048) ∧ Real.sin (10633/2048) ≤ (-4436115703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((9910007201/10000000000) ≤ Real.cos (12593/2048) ∧ Real.cos (12593/2048) ≤ (4955003601/5000000000)) ∧ ((-10708523/80000000) ≤ Real.sin (12593/2048) ∧ Real.sin (12593/2048) ≤ (-669282687/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 69 128 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 68 128 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((3621622511/5000000000) ≤ Real.cos (779/1024) ∧ Real.cos (779/1024) ≤ (7243245023/10000000000)) ∧ ((1378918439/2000000000) ≤ Real.sin (779/1024) ∧ Real.sin (779/1024) ≤ (1723648049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 69 128 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 68 128 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 69 128 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 68 128 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((-7336887681/10000000000) ≤ Real.cos (613/256) ∧ Real.cos (613/256) ≤ (-11463887/15625000)) ∧ ((6794856817/10000000000) ≤ Real.sin (613/256) ∧ Real.sin (613/256) ≤ (3397428409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 69 128 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 68 128 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((-4905399951/5000000000) ≤ Real.cos (6833/2048) ∧ Real.cos (6833/2048) ≤ (-9810799901/10000000000)) ∧ ((-968014113/5000000000) ≤ Real.sin (6833/2048) ∧ Real.sin (6833/2048) ≤ (-77441129/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((4625213313/5000000000) ≤ Real.cos (399/1024) ∧ Real.cos (399/1024) ≤ (9250426627/10000000000)) ∧ ((1899316141/5000000000) ≤ Real.sin (399/1024) ∧ Real.sin (399/1024) ≤ (3798632283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-1176456103/1250000000) ≤ Real.cos (1785/512) ∧ Real.cos (1785/512) ≤ (-9411648823/10000000000)) ∧ ((-3379477241/10000000000) ≤ Real.sin (1785/512) ∧ Real.sin (1785/512) ≤ (-84486931/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((2411691233/2500000000) ≤ Real.cos (6161/1024) ∧ Real.cos (6161/1024) ≤ (9646764933/10000000000)) ∧ ((-329296749/1250000000) ≤ Real.sin (6161/1024) ∧ Real.sin (6161/1024) ≤ (-2634373991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-2972033049/10000000000) ≤ Real.cos (3835/2048) ∧ Real.cos (3835/2048) ≤ (-371504131/1250000000)) ∧ ((2387035551/2500000000) ≤ Real.sin (3835/2048) ∧ Real.sin (3835/2048) ≤ (1909628441/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-8339982533/10000000000) ≤ Real.cos (7631/2048) ∧ Real.cos (7631/2048) ≤ (-2084995633/2500000000)) ∧ ((-1379417707/2500000000) ≤ Real.sin (7631/2048) ∧ Real.sin (7631/2048) ≤ (-5517670827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((3017815977/5000000000) ≤ Real.cos (5489/1024) ∧ Real.cos (5489/1024) ≤ (1207126391/2000000000)) ∧ ((-7973151631/10000000000) ≤ Real.sin (5489/1024) ∧ Real.sin (5489/1024) ≤ (-797315163/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((8579395543/10000000000) ≤ Real.cos (1105/2048) ∧ Real.cos (1105/2048) ≤ (1072424443/1250000000)) ∧ ((5137506409/10000000000) ≤ Real.sin (1105/2048) ∧ Real.sin (1105/2048) ≤ (513750641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-2873972767/10000000000) ≤ Real.cos (1907/1024) ∧ Real.cos (1907/1024) ≤ (-1436986383/5000000000)) ∧ ((1915622933/2000000000) ≤ Real.sin (1907/1024) ∧ Real.sin (1907/1024) ≤ (4789057333/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-9974257511/10000000000) ≤ Real.cos (6287/2048) ∧ Real.cos (6287/2048) ≤ (-997425751/1000000000)) ∧ ((717068409/10000000000) ≤ Real.sin (6287/2048) ∧ Real.sin (6287/2048) ≤ (71706841/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-2535104299/5000000000) ≤ Real.cos (4281/1024) ∧ Real.cos (4281/1024) ≤ (-5070208597/10000000000)) ∧ ((-8619337839/10000000000) ≤ Real.sin (4281/1024) ∧ Real.sin (4281/1024) ≤ (-4309668919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((2382174717/5000000000) ≤ Real.cos (2667/512) ∧ Real.cos (2667/512) ≤ (952869887/2000000000)) ∧ ((-4396048637/5000000000) ≤ Real.sin (2667/512) ∧ Real.sin (2667/512) ≤ (-8792097273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((9932004449/10000000000) ≤ Real.cos (12629/2048) ∧ Real.cos (12629/2048) ≤ (198640089/200000000)) ∧ ((-291042051/2500000000) ≤ Real.sin (12629/2048) ∧ Real.sin (12629/2048) ≤ (-1164168203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((7117509247/10000000000) ≤ Real.cos (1595/2048) ∧ Real.cos (1595/2048) ≤ (55605541/78125000)) ∧ ((3512159667/5000000000) ≤ Real.sin (1595/2048) ∧ Real.sin (1595/2048) ≤ (1404863867/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-497885489/10000000000) ≤ Real.cos (3319/2048) ∧ Real.cos (3319/2048) ≤ (-31117843/625000000)) ∧ ((9987597811/10000000000) ≤ Real.sin (3319/2048) ∧ Real.sin (3319/2048) ≤ (2496899453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-3732471921/5000000000) ≤ Real.cos (4943/2048) ∧ Real.cos (4943/2048) ≤ (-7464943841/10000000000)) ∧ ((133078343/200000000) ≤ Real.sin (4943/2048) ∧ Real.sin (4943/2048) ≤ (6653917151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-9997475637/10000000000) ≤ Real.cos (405/128) ∧ Real.cos (405/128) ≤ (-2499368909/2500000000)) ∧ ((-224679557/10000000000) ≤ Real.sin (405/128) ∧ Real.sin (405/128) ≤ (-56169889/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 69 128 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 68 128 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 70 128 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 69 128 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 70 128 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 69 128 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 70 128 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 69 128 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt211 : ((-9802197261/10000000000) ≤ Real.cos (3421/1024) ∧ Real.cos (3421/1024) ≤ (-490109863/500000000)) ∧ ((-98956163/500000000) ≤ Real.sin (3421/1024) ∧ Real.sin (3421/1024) ≤ (-1979123259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-898659403/1000000000) ≤ Real.cos (43/16) ∧ Real.cos (43/16) ≤ (-8986594029/10000000000)) ∧ ((438647099/1000000000) ≤ Real.sin (43/16) ∧ Real.sin (43/16) ≤ (4386470991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((1843336671/2000000000) ≤ Real.cos (51/128) ∧ Real.cos (51/128) ≤ (2304170839/2500000000)) ∧ ((3879787097/10000000000) ≤ Real.sin (51/128) ∧ Real.sin (51/128) ≤ (1939893549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-9374803523/10000000000) ≤ Real.cos (3581/1024) ∧ Real.cos (3581/1024) ≤ (-4687401761/5000000000)) ∧ ((-435047751/1250000000) ≤ Real.sin (3581/1024) ∧ Real.sin (3581/1024) ≤ (-3480382007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((9676973413/10000000000) ≤ Real.cos (6173/1024) ∧ Real.cos (6173/1024) ≤ (4838486707/5000000000)) ∧ ((-2521147667/10000000000) ≤ Real.sin (6173/1024) ∧ Real.sin (6173/1024) ≤ (-1260573833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-4131884267/5000000000) ≤ Real.cos (7659/2048) ∧ Real.cos (7659/2048) ≤ (-8263768533/10000000000)) ∧ ((-5631174801/10000000000) ≤ Real.sin (7659/2048) ∧ Real.sin (7659/2048) ≤ (-14077937/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((6151774449/10000000000) ≤ Real.cos (43/8) ∧ Real.cos (43/8) ≤ (123035489/200000000)) ∧ ((-1970971701/2500000000) ≤ Real.sin (43/8) ∧ Real.sin (43/8) ≤ (-7883886803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((1700130137/2000000000) ≤ Real.cos (71/128) ∧ Real.cos (71/128) ≤ (4250325343/5000000000)) ∧ ((1053355361/2000000000) ≤ Real.sin (71/128) ∧ Real.sin (71/128) ≤ (2633388403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((-30232739/100000000) ≤ Real.cos (1923/1024) ∧ Real.cos (1923/1024) ≤ (-3023273899/10000000000)) ∧ ((595752593/625000000) ≤ Real.sin (1923/1024) ∧ Real.sin (1923/1024) ≤ (9532041489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((-9984516517/10000000000) ≤ Real.cos (395/128) ∧ Real.cos (395/128) ≤ (-2496129129/2500000000)) ∧ ((556264261/10000000000) ≤ Real.sin (395/128) ∧ Real.sin (395/128) ≤ (278132131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-2463211003/5000000000) ≤ Real.cos (2149/512) ∧ Real.cos (2149/512) ≤ (-985284401/2000000000)) ∧ ((-8702319589/10000000000) ≤ Real.sin (2149/512) ∧ Real.sin (2149/512) ≤ (-2175579897/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((491815401/1000000000) ≤ Real.cos (669/128) ∧ Real.cos (669/128) ≤ (4918154011/10000000000)) ∧ ((-1741398991/2000000000) ≤ Real.sin (669/128) ∧ Real.sin (669/128) ≤ (-4353497477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((9951414807/10000000000) ≤ Real.cos (6333/1024) ∧ Real.cos (6333/1024) ≤ (1243926851/1250000000)) ∧ ((-984552353/10000000000) ≤ Real.sin (6333/1024) ∧ Real.sin (6333/1024) ≤ (-30767261/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-683105909/10000000000) ≤ Real.cos (3357/2048) ∧ Real.cos (3357/2048) ≤ (-170776477/2500000000)) ∧ ((9976641033/10000000000) ≤ Real.sin (3357/2048) ∧ Real.sin (3357/2048) ≤ (4988320517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-7590293037/10000000000) ≤ Real.cos (2491/1024) ∧ Real.cos (2491/1024) ≤ (-1897573259/2500000000)) ∧ ((1302112923/2000000000) ≤ Real.sin (2491/1024) ∧ Real.sin (2491/1024) ≤ (813820577/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((-9991180837/10000000000) ≤ Real.cos (815/256) ∧ Real.cos (815/256) ≤ (-2497795209/2500000000)) ∧ ((-209943743/5000000000) ≤ Real.sin (815/256) ∧ Real.sin (815/256) ≤ (-83977497/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-244810419/250000000) ≤ Real.cos (1713/512) ∧ Real.cos (1713/512) ≤ (-9792416759/10000000000)) ∧ ((-253370221/1250000000) ≤ Real.sin (1713/512) ∧ Real.sin (1713/512) ≤ (-2026961767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((1793026/1953125) ≤ Real.cos (835/2048) ∧ Real.cos (835/2048) ≤ (9180293121/10000000000)) ∧ ((1982562623/5000000000) ≤ Real.sin (835/2048) ∧ Real.sin (835/2048) ≤ (3965125247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-2334655949/2500000000) ≤ Real.cos (7183/2048) ∧ Real.cos (7183/2048) ≤ (-1867724759/2000000000)) ∧ ((-3576325713/10000000000) ≤ Real.sin (7183/2048) ∧ Real.sin (7183/2048) ≤ (-223520357/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((4852926489/5000000000) ≤ Real.cos (6185/1024) ∧ Real.cos (6185/1024) ≤ (9705852979/10000000000)) ∧ ((-2407575119/10000000000) ≤ Real.sin (6185/1024) ∧ Real.sin (6185/1024) ≤ (-1203787559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-321810579/1000000000) ≤ Real.cos (243/128) ∧ Real.cos (243/128) ≤ (-3218105789/10000000000)) ∧ ((4734020361/5000000000) ≤ Real.sin (243/128) ∧ Real.sin (243/128) ≤ (9468040723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-4093004947/5000000000) ≤ Real.cos (7687/2048) ∧ Real.cos (7687/2048) ≤ (-8186009893/10000000000)) ∧ ((-5743626209/10000000000) ≤ Real.sin (7687/2048) ∧ Real.sin (7687/2048) ≤ (-179488319/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((313329847/500000000) ≤ Real.cos (5519/1024) ∧ Real.cos (5519/1024) ≤ (6266596941/10000000000)) ∧ ((-7792930309/10000000000) ≤ Real.sin (5519/1024) ∧ Real.sin (5519/1024) ≤ (-1948232577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((8419958193/10000000000) ≤ Real.cos (1167/2048) ∧ Real.cos (1167/2048) ≤ (4209979097/5000000000)) ∧ ((5394840499/10000000000) ≤ Real.sin (1167/2048) ∧ Real.sin (1167/2048) ≤ (10789681/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-3176467249/10000000000) ≤ Real.cos (3879/2048) ∧ Real.cos (3879/2048) ≤ (-198529203/625000000)) ∧ ((237052283/250000000) ≤ Real.sin (3879/2048) ∧ Real.sin (3879/2048) ≤ (9482091321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-1998475011/2000000000) ≤ Real.cos (3177/1024) ∧ Real.cos (3177/1024) ≤ (-4996187527/5000000000)) ∧ ((78087329/2000000000) ≤ Real.sin (3177/1024) ∧ Real.sin (3177/1024) ≤ (195218323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-4776988569/10000000000) ≤ Real.cos (8631/2048) ∧ Real.cos (8631/2048) ≤ (-597123571/1250000000)) ∧ ((-2196309123/2500000000) ≤ Real.sin (8631/2048) ∧ Real.sin (8631/2048) ≤ (-8785236491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((5066229763/10000000000) ≤ Real.cos (10739/2048) ∧ Real.cos (10739/2048) ≤ (1266557441/2500000000)) ∧ ((-8621677099/10000000000) ≤ Real.sin (10739/2048) ∧ Real.sin (10739/2048) ≤ (-4310838549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((9967183093/10000000000) ≤ Real.cos (6351/1024) ∧ Real.cos (6351/1024) ≤ (4983591547/5000000000)) ∧ ((-809482043/10000000000) ≤ Real.sin (6351/1024) ∧ Real.sin (6351/1024) ≤ (-404741021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((1371111271/2000000000) ≤ Real.cos (835/1024) ∧ Real.cos (835/1024) ≤ (1713889089/2500000000)) ∧ ((1820050601/2500000000) ≤ Real.sin (835/1024) ∧ Real.sin (835/1024) ≤ (1456040481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-868091159/10000000000) ≤ Real.cos (3395/2048) ∧ Real.cos (3395/2048) ≤ (-434045579/5000000000)) ∧ ((311320301/312500000) ≤ Real.sin (3395/2048) ∧ Real.sin (3395/2048) ≤ (9962249633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-1928222453/2500000000) ≤ Real.cos (5021/2048) ∧ Real.cos (5021/2048) ≤ (-7712889811/10000000000)) ∧ ((1591212799/2500000000) ≤ Real.sin (5021/2048) ∧ Real.sin (5021/2048) ≤ (6364851197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-1247671737/1250000000) ≤ Real.cos (6559/2048) ∧ Real.cos (6559/2048) ≤ (-1996274779/2000000000)) ∧ ((-610061601/10000000000) ≤ Real.sin (6559/2048) ∧ Real.sin (6559/2048) ≤ (-762577/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-715166043/1000000000) ≤ Real.cos (8019/2048) ∧ Real.cos (8019/2048) ≤ (-7151660429/10000000000)) ∧ ((-6989545987/10000000000) ≤ Real.sin (8019/2048) ∧ Real.sin (8019/2048) ≤ (-3494772993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp248 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (69/128) 69 128 (3337207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 68 128 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt250 : ((-1188456997/10000000000) ≤ Real.cos (9407/2048) ∧ Real.cos (9407/2048) ≤ (-297114249/2500000000)) ∧ ((-1241140919/1250000000) ≤ Real.sin (9407/2048) ∧ Real.sin (9407/2048) ≤ (-9929127351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp251 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (69/128) 69 128 (3250579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((21:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3328827/16777216) :=
  rpow_hi 21 (by norm_num) (17/32) 68 128 (3328827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 70 128 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 69 128 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (35/64) 70 128 (3260009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 69 128 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-842067819/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-167205239/250000000) := imul_px (-842067819/1250000000) (-167205239/250000000) hp2 hc2 (by norm_num)
  have hi2 : (-639328041/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-603813329/5000000000) := imul_px (-639328041/5000000000) (-603813329/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (407932181/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (82794761/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-639328041/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-603813329/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2441846173/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-961083131/2000000000) := imul_px (-2441846173/5000000000) (-961083131/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2473049311/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2565063793/10000000000) := imul_nn (2473049311/10000000000) (2565063793/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-810117449/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-298725043/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1194393229/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (271487427/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (862273001/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4389329451/10000000000) := imul_nn (862273001/2000000000) (4389329451/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (811010867/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (860014157/5000000000) := imul_nn (811010867/5000000000) (860014157/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2691130107/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (723926059/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2816414963/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3077465449/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3952761217/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-96887041/250000000) := imul_px (-3952761217/10000000000) (-96887041/250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1340627961/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-309968379/2500000000) := imul_px (-1340627961/10000000000) (-309968379/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-126163111/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-244944351/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (737893501/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1837591933/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (27552939/78125000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3603167241/10000000000) := imul_nn (27552939/78125000) (3603167241/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-113948579/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1038274143/10000000000) := imul_px (-113948579/1000000000) (-1038274143/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1132572541/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2623389837/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (84075303/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (79931779/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-963626949/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-863746141/10000000000) := imul_px (-963626949/10000000000) (-863746141/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (326287823/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3337106927/10000000000) := imul_nn (326287823/1000000000) (3337106927/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1301518133/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (109977731/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1799589721/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4136424717/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1378897379/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2667271331/10000000000) := imul_px (-1378897379/5000000000) (-2667271331/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1713836511/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-161129091/1000000000) := imul_px (-1713836511/10000000000) (-161129091/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-11650213/80000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-181525527/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1885342931/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2525133807/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1662478039/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (352583103/2000000000) := imul_nn (1662478039/10000000000) (352583103/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2486686083/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2394814059/10000000000) := imul_px (-2486686083/10000000000) (-2394814059/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (103100707/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (21382197/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-37583947/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32579937/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2424134777/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (156876977/625000000) := imul_nn (2424134777/10000000000) (156876977/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1302857367/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (350638911/2500000000) := imul_nn (1302857367/10000000000) (350638911/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2630336191/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (420664939/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (140302843/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (11975589/78125000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-713225521/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-618503907/10000000000) := imul_px (-713225521/10000000000) (-618503907/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2550253331/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1310081261/5000000000) := imul_nn (2550253331/10000000000) (1310081261/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (191711067/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (549363121/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1625883773/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2076518957/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-319721033/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-499789329/2000000000) := imul_px (-319721033/1250000000) (-499789329/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (121244883/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (331052631/10000000000) := imul_nn (121244883/5000000000) (331052631/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-320328797/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1549181/62500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (109195541/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (896818109/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-685495989/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-637321967/5000000000) := imul_px (-685495989/5000000000) (-637321967/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-3261951/15625000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-80053027/400000000) := imul_px (-3261951/15625000) (-80053027/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-502912393/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-513387487/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (43956521/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (248276487/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (976382007/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1070911041/10000000000) := imul_nn (976382007/10000000000) (1070911041/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2141310719/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1030991591/5000000000) := imul_px (-2141310719/10000000000) (-1030991591/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-207053513/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (44136067/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-734702047/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (52597711/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1095471393/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2251303437/10000000000) := imul_nn (1095471393/5000000000) (2251303437/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-405266881/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-31752779/1000000000) := imul_px (-405266881/10000000000) (-31752779/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (1155675221/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (143464969/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-35624029/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (51626949/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (314688819974108567/8192000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (187445/262144) (197067/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (751/1024) (4811/262144) (by norm_num) hx16
  have hc16r : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1887972313/2500000000) := cos_encl2 _ (751/1024) (isub (3652467709/5000000000) (1887972313/2500000000) (imul_nn (3713893391/5000000000) (116078717/156250000) pt42.1 hd16.1 (by norm_num)) (imul_px (-30712841/2500000000) (30712841/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6830323561/10000000000) := sin_encl2 _ (751/1024) (iadd (1280569/1953125) (6830323561/10000000000) (imul_nn (3346427381/5000000000) (6693982079/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-68170741/5000000000) (68170741/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1887972313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6830323561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (156929911/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1657878749/10000000000) := imul_nn (156929911/1000000000) (1657878749/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (88032353/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (749736119/5000000000) := imul_nn (88032353/625000000) (749736119/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2724974331/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3953318253/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3356859/125000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (200340767/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (160784857275136913/4096000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1669817/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3223/2048) (19641/1048576) (by norm_num) hx17
  have hc17r : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (78987069/5000000000) := cos_encl2 _ (3223/2048) (isub (-43330349/2000000000) (78987069/5000000000) (imul_py (-14670689/5000000000) (-29336229/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-187310367/10000000000) (187310367/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250063319/1250000000) := sin_encl2 _ (3223/2048) (iadd (999765309/1000000000) (1250063319/1250000000) (imul_nn (9998202687/10000000000) (1999991391/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-549597/10000000000) (549597/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (78987069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250063319/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-11502727/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (8387347/2500000000) := imul_px (-11502727/2500000000) (8387347/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (415348899/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (424766837/2000000000) := imul_nn (415348899/2000000000) (424766837/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2678963423/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3986867641/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (469058643/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3726560321/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (82014298630276981/2048000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615233/262144) (625343/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2423/1024) (5055/262144) (by norm_num) hx18
  have hc18r : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3502615113/5000000000) := cos_encl2 _ (2423/1024) (isub (-3638259891/5000000000) (-3502615113/5000000000) (imul_py (-1785384723/2500000000) (-1785052779/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-13498089/1000000000) (13498089/1000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7137599703/10000000000) := sin_encl2 _ (2423/1024) (iadd (1372174693/2000000000) (7137599703/10000000000) (imul_nn (874823233/1250000000) (874985913/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-137712399/10000000000) (137712399/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3502615113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7137599703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-748888109/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-281947429/2000000000) := imul_px (-748888109/5000000000) (-281947429/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (276137339/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1469181341/10000000000) := imul_nn (276137339/2000000000) (1469181341/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (236237441/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2516729/9765625) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (372597991/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2597870831/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (668387648270568273/16384000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5226747242894417317/128000000000000000) := imul_nn (668387648270568273/16384000000000000) (5226747242894417317/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1622991/524288) (1643569/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1595/512) (10289/524288) (by norm_num) hx19
  have hc19r : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989429291/10000000000) := cos_encl2 _ (1595/512) (isub (-625106159/625000000) (-9989429291/10000000000) (imul_py (-9996526407/10000000000) (-2498650357/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-5172137/10000000000) (5172137/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (459731199/10000000000) := sin_encl2 _ (1595/512) (iadd (67322581/10000000000) (459731199/10000000000) (imul_nn (131750757/5000000000) (131776133/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-196178933/10000000000) (196178933/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9989429291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (459731199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-399747429/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-390177071/2000000000) := imul_px (-399747429/2000000000) (-390177071/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (13147761/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (45936289/5000000000) := imul_nn (13147761/10000000000) (45936289/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-40877497/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (626245141/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3739127671/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (33047589/62500000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (680031226096542123/16384000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42542394016752950287/1024000000000000000) := imul_nn (680031226096542123/16384000000000000) (42542394016752950287/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1995805/524288) (2016739/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (7837/2048) (10467/524288) (by norm_num) hx20
  have hc20r : (-196752051/250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7615901509/10000000000) := cos_encl2 _ (7837/2048) (isub (-196752051/250000000) (-7615901509/10000000000) (imul_py (-7743763383/10000000000) (-3871110083/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-126318657/10000000000) (126318657/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-6481851037/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234278749/2000000000) := sin_encl2 _ (7837/2048) (iadd (-6481851037/10000000000) (-1234278749/2000000000) (imul_py (-1265450571/2000000000) (-6325991927/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-77299091/5000000000) (77299091/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-196752051/250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7615901509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-6481851037/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1234278749/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-382312799/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1445625847/10000000000) := imul_px (-382312799/2500000000) (-1445625847/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-629750643/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-234286809/2000000000) := imul_px (-629750643/5000000000) (-234286809/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-146675071/625000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-409690353/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (495925277/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (823236039/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (691106593363003187/16384000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (270220394613269177/6400000000000000) := imul_nn (691106593363003187/16384000000000000) (270220394613269177/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4700433/1048576) (4742895/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4611/1024) (21231/1048576) (by norm_num) hx21
  have hc21r : (-1138679809/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470208747/2500000000) := cos_encl2 _ (4611/1024) (isub (-1138679809/5000000000) (-470208747/2500000000) (imul_py (-519827603/2500000000) (-1039442097/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99024603/5000000000) (99024603/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9823535629/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9737329123/10000000000) := sin_encl2 _ (4611/1024) (iadd (-9823535629/10000000000) (-9737329123/10000000000) (imul_py (-78251479/80000000) (-9779429877/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-21050377/5000000000) (21050377/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1138679809/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-470208747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9823535629/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9737329123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-215433519/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-86870403/2500000000) := imul_px (-215433519/5000000000) (-86870403/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-58080387/312500000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-71958313/400000000) := imul_px (-58080387/312500000) (-71958313/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-1388834087/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-583431159/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (621054001/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (231722237/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (701666636912123671/16384000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (43895893880154183813/1024000000000000000) := imul_nn (701666636912123671/16384000000000000) (43895893880154183813/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1343997/262144) (1354755/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (5271/1024) (5379/262144) (by norm_num) hx22
  have hc22r : (1611117/4000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (440083333/1000000000) := cos_encl2 _ (5271/1024) (isub (1611117/4000000) (440083333/1000000000) (imul_nn (4213869269/10000000000) (4214756561/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-186076769/10000000000) (186076769/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-9154880837/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8980004413/10000000000) := sin_encl2 _ (5271/1024) (iadd (-9154880837/10000000000) (-8980004413/10000000000) (imul_py (-1813679433/2000000000) (-1813297617/2000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-10810459/1250000000) (10810459/1250000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1611117/4000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (440083333/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-9154880837/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8980004413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (181293283/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (811704463/10000000000) := imul_nn (181293283/2500000000) (811704463/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1688556933/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-808390443/5000000000) := imul_px (-1688556933/10000000000) (-808390443/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1026247521/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-71031571/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-266875733/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (175110371/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (355878593507851381/8192000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44527153360422597447/1024000000000000000) := imul_nn (355878593507851381/8192000000000000) (44527153360422597447/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3010933/524288) (3032715/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (2951/512) (10891/524288) (by norm_num) hx23
  have hc23r : (1715121333/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4391868643/5000000000) := cos_encl2 _ (2951/512) (isub (1715121333/2000000000) (4391868643/5000000000) (imul_nn (4339367761/5000000000) (8680608429/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-103128857/10000000000) (103128857/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-40194531/78125000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-478318541/1000000000) := sin_encl2 _ (2951/512) (iadd (-40194531/78125000) (-478318541/1000000000) (imul_py (-2482289131/5000000000) (-1240876779/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-90160853/5000000000) (90160853/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1715121333/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4391868643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-40194531/78125000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-478318541/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (753184093/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (395298167/2500000000) := imul_nn (753184093/5000000000) (395298167/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-926152257/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-840201587/10000000000) := imul_px (-926152257/10000000000) (-840201587/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-68265857/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1226034813/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1993655189/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-139760103/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (-22221881/400000000) (61865933/2500000000) hM hS23 (by norm_num)
  have e2 := imul_px (-13824168623/5000000000) (-1936373497/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (17323234139/5000000000) (9091857841/2500000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (6442584007/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (34678521599/10000000000) := iadd (6442584007/10000000000) (34678521599/10000000000) (iadd (-28203884271/10000000000) (-337781953/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3786888419/5000000000) (8501425967/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (1555923/250000000) (28230469/312500000) hM hI23 (by norm_num)
  have f3 := icmul (-21301501911/10000000000) (-19324636501/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (2169496931/2000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (1529684677/400000000) := isub (2169496931/2000000000) (1529684677/400000000) (isub (-4238575923/5000000000) (8470307507/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-89559741/1250000000) (-335402291/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-12844031447/10000000000) (-11640976577/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-4339363/3200000) (-12311781159/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4174140359/2000000000) (4385647867/2000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (374152269/10000000000) (209831371/5000000000) hM hi23 (by norm_num)
  have hYI := isub (20451039053/10000000000) (10777043533/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-96288658619/500000000) (-480510035157/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (12989044189/10000000000) (3792076111/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-7612546051/250000000) (-57906002401/2000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-70240797/500000000) (-545670777/5000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-15295332899/500000000) (-290621353559/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1956628293/10000000000) (1199200589/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (161490117643/10000000000) (178355917007/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-88199644357/5000000000) (-31818343293/2000000000) g3 g4 (by norm_num)
  have hPR2 : (11490117129/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (40405800369/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-35542921/625000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (27440178137/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11490117129/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 23 σ t (35/64) (71/128) (14201/1024) (94379/524288) (11490117129/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp66 rp67 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3350080777/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6652089019/10000000000) := imul_px (-3350080777/5000000000) (-6652089019/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1271750643/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-600552357/5000000000) := imul_px (-1271750643/10000000000) (-600552357/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1649919223/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3347910981/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1271750643/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-600552357/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp68 rp69 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4841955451/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4764347729/10000000000) := imul_px (-4841955451/10000000000) (-4764347729/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2451914197/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1271571153/5000000000) := imul_nn (2451914197/10000000000) (1271571153/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-308423401/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-354109187/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (590081777/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (167754699/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (533115351/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4342048081/10000000000) := imul_nn (533115351/1250000000) (4342048081/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1604549251/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (42537509/250000000) := imul_nn (1604549251/10000000000) (42537509/250000000) hp4 hs4 (by norm_num)
  have hS4 : (2722805803/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2925611333/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (556942561/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (95110561/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp72 rp73 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1951685871/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-765411403/2000000000) := imul_px (-1951685871/5000000000) (-765411403/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-330969227/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-612190571/5000000000) := imul_px (-330969227/2500000000) (-612190571/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1180565939/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-450722841/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1460835897/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (181915681/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp74 rp75 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3477751999/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1776540559/5000000000) := imul_nn (3477751999/10000000000) (1776540559/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-561823137/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-511920771/5000000000) := imul_px (-561823137/5000000000) (-511920771/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (114859303/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (662908859/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (337189623/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (198828817/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp76 rp77 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-47454413/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-850714447/10000000000) := imul_px (-47454413/500000000) (-850714447/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3213649841/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (82168961/250000000) := imul_nn (3213649841/10000000000) (82168961/250000000) hp7 hs7 (by norm_num)
  have hS7 : (6740489/50000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1800920989/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (443854933/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1020518427/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-678338707/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-262428997/1000000000) := imul_px (-678338707/2500000000) (-262428997/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1686219237/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-792662997/5000000000) := imul_px (-1686219237/10000000000) (-792662997/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-341314257/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-823368981/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1864620227/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1248373857/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1634183637/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (43322797/250000000) := imul_nn (1634183637/10000000000) (43322797/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-61109109/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-147128483/625000000) := imul_px (-61109109/250000000) (-147128483/625000000) hp9 hs9 (by norm_num)
  have hS9 : (268926609/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (909542899/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-579744133/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (71345993/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp82 rp83 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (148807299/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2465282697/10000000000) := imul_nn (148807299/625000000) (2465282697/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1279629747/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1377550831/10000000000) := imul_nn (1279629747/10000000000) (1377550831/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2649843393/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (843706399/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (349942807/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1520242817/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp84 rp85 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-174997161/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-151756273/2500000000) := imul_px (-174997161/2500000000) (-151756273/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1251461589/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (642883617/2500000000) := imul_nn (1251461589/5000000000) (642883617/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1949854749/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (345975063/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (400351099/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (818355457/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp86 rp87 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2508592359/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-612725487/2500000000) := imul_px (-2508592359/10000000000) (-612725487/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (237827663/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (324687781/10000000000) := imul_nn (237827663/10000000000) (324687781/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-55873761/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (79224639/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (688127291/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2208232533/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1343792639/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1249356037/10000000000) := imul_px (-1343792639/10000000000) (-1249356037/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2046231429/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1961621003/10000000000) := imul_px (-2046231429/10000000000) (-1961621003/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1902530249/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-932457481/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (697202513/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2454844063/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (119557173/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1049057683/10000000000) := imul_nn (119557173/1250000000) (1049057683/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1048807219/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-403981029/2000000000) := imul_px (-1048807219/5000000000) (-403981029/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-189214573/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (58300101/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-175802353/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (217469459/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2145076627/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2204173793/10000000000) := imul_nn (2145076627/10000000000) (2204173793/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-39678287/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-77720131/2500000000) := imul_px (-39678287/1000000000) (-77720131/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (599501881/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (464154799/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-549996141/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (62029197/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp94 rp95 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (314688819974108567/8192000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (187445/262144) (197067/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (751/1024) (4811/262144) (by norm_num) hx16
  have hc16r : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1887972313/2500000000) := cos_encl2 _ (751/1024) (isub (3652467709/5000000000) (1887972313/2500000000) (imul_nn (3713893391/5000000000) (116078717/156250000) pt42.1 hd16.1 (by norm_num)) (imul_px (-30712841/2500000000) (30712841/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6830323561/10000000000) := sin_encl2 _ (751/1024) (iadd (1280569/1953125) (6830323561/10000000000) (imul_nn (3346427381/5000000000) (6693982079/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-68170741/5000000000) (68170741/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1887972313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6830323561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (47989767/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (405588443/2500000000) := imul_nn (47989767/312500000) (405588443/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1378336269/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (183417699/1250000000) := imul_nn (1378336269/10000000000) (183417699/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (1367338153/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3943127767/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (278343987/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (795699993/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp96 rp97 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (160784857275136913/4096000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1669817/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3223/2048) (19641/1048576) (by norm_num) hx17
  have hc17r : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (78987069/5000000000) := cos_encl2 _ (3223/2048) (isub (-43330349/2000000000) (78987069/5000000000) (imul_py (-14670689/5000000000) (-29336229/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-187310367/10000000000) (187310367/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250063319/1250000000) := sin_encl2 _ (3223/2048) (iadd (999765309/1000000000) (1250063319/1250000000) (imul_nn (9998202687/10000000000) (1999991391/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-549597/10000000000) (549597/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (78987069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250063319/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-45003659/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (32814941/10000000000) := imul_px (-45003659/10000000000) (32814941/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (507820547/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2077340207/10000000000) := imul_nn (507820547/2500000000) (2077340207/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2689672647/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (993985677/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (92385047/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3668740193/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp98 rp99 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (82014298630276981/2048000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615233/262144) (625343/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2423/1024) (5055/262144) (by norm_num) hx18
  have hc18r : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3502615113/5000000000) := cos_encl2 _ (2423/1024) (isub (-3638259891/5000000000) (-3502615113/5000000000) (imul_py (-1785384723/2500000000) (-1785052779/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-13498089/1000000000) (13498089/1000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7137599703/10000000000) := sin_encl2 _ (2423/1024) (iadd (1372174693/2000000000) (7137599703/10000000000) (imul_nn (874823233/1250000000) (874985913/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-137712399/10000000000) (137712399/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3502615113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7137599703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1464333803/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1378260571/10000000000) := imul_px (-1464333803/10000000000) (-1378260571/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1349858759/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (718188697/5000000000) := imul_nn (1349858759/10000000000) (718188697/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (306334711/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2597682137/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1829742467/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5105117587/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp100 rp101 h1 h2
  have hx19r : (668387648270568273/16384000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5226747242894417317/128000000000000000) := imul_nn (668387648270568273/16384000000000000) (5226747242894417317/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1622991/524288) (1643569/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1595/512) (10289/524288) (by norm_num) hx19
  have hc19r : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989429291/10000000000) := cos_encl2 _ (1595/512) (isub (-625106159/625000000) (-9989429291/10000000000) (imul_py (-9996526407/10000000000) (-2498650357/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-5172137/10000000000) (5172137/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (459731199/10000000000) := sin_encl2 _ (1595/512) (iadd (67322581/10000000000) (459731199/10000000000) (imul_nn (131750757/5000000000) (131776133/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-196178933/10000000000) (196178933/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9989429291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (459731199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1953284461/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-381304057/2000000000) := imul_px (-1953284461/10000000000) (-381304057/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (100381/78125000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (89783331/10000000000) := imul_nn (100381/78125000) (89783331/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-727945617/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (172790463/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1836166851/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2597450459/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp102 rp103 h1 h2
  have hx20r : (680031226096542123/16384000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42542394016752950287/1024000000000000000) := imul_nn (680031226096542123/16384000000000000) (42542394016752950287/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1995805/524288) (2016739/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (7837/2048) (10467/524288) (by norm_num) hx20
  have hc20r : (-196752051/250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7615901509/10000000000) := cos_encl2 _ (7837/2048) (isub (-196752051/250000000) (-7615901509/10000000000) (imul_py (-7743763383/10000000000) (-3871110083/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-126318657/10000000000) (126318657/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-6481851037/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234278749/2000000000) := sin_encl2 _ (7837/2048) (iadd (-6481851037/10000000000) (-1234278749/2000000000) (imul_py (-1265450571/2000000000) (-6325991927/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-77299091/5000000000) (77299091/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-196752051/250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7615901509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-6481851037/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1234278749/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-746937961/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-70609261/500000000) := imul_px (-746937961/5000000000) (-70609261/500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1230365979/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1144336101/10000000000) := imul_px (-1230365979/10000000000) (-1144336101/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2221821539/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-90127921/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2441967723/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (4050564817/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp104 rp105 h1 h2
  have hx21r : (691106593363003187/16384000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (270220394613269177/6400000000000000) := imul_nn (691106593363003187/16384000000000000) (270220394613269177/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4700433/1048576) (4742895/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4611/1024) (21231/1048576) (by norm_num) hx21
  have hc21r : (-1138679809/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470208747/2500000000) := cos_encl2 _ (4611/1024) (isub (-1138679809/5000000000) (-470208747/2500000000) (imul_py (-519827603/2500000000) (-1039442097/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99024603/5000000000) (99024603/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9823535629/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9737329123/10000000000) := sin_encl2 _ (4611/1024) (iadd (-9823535629/10000000000) (-9737329123/10000000000) (imul_py (-78251479/80000000) (-9779429877/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-21050377/5000000000) (21050377/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1138679809/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-470208747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9823535629/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9737329123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-210369829/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-84828551/2500000000) := imul_px (-210369829/5000000000) (-84828551/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-453721821/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1756674089/10000000000) := imul_px (-453721821/2500000000) (-1756674089/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2642561197/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-265084393/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (627080439/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (286736341/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (463897687/10000000000) (588382767/5000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (4344093617/5000000000) (15906026479/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (-4417766409/5000000000) (-1781399571/2500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (316552103/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (1616451263/625000000) := iadd (316552103/10000000000) (1616451263/625000000) (iadd (9152084921/10000000000) (8247204623/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-18323736113/5000000000) (-293819127/200000000) hT hS21 (by norm_num)
  have f2 := imul_py (-204299643/2000000000) (-68586923/2500000000) hM hI21 (by norm_num)
  have f3 := icmul (-9528158241/2500000000) (-36890155869/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (103406267/2000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (24443174829/10000000000) := isub (103406267/2000000000) (24443174829/10000000000) (isub (-18186562267/5000000000) (-2733891627/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (37112491/2500000000) (187360629/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-2516915461/1000000000) (-24338685193/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-12510352323/5000000000) (-6037831141/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1166977321/2000000000) (-4701191669/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (768544913/10000000000) (404095997/5000000000) hM hi21 (by norm_num)
  have hYI := isub (-6643078599/10000000000) (-2734868291/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-962882313729/5000000000) (-961015797853/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15153884887/10000000000) (17335205079/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (13043452419/2000000000) (3240982203/400000000) hw hr21 (by norm_num)
  have g2 := imul_px (-3146144327/10000000000) (-665510923/2500000000) hwi hi21 (by norm_num)
  have hZ := iadd (7758889721/1250000000) (78362511383/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-364680413/5000000000) (-257096419/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (337638310241/10000000000) (87376143359/2500000000) hw hi21 (by norm_num)
  have hZI := isub (-175116967131/5000000000) (-338152503079/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1579816043/1250000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (19342267439/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (931041213/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (26422839117/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1579816043/1250000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (931041213/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (71/128) (9/16) (14201/1024) (774893/4194304) (1579816043/1250000000) (931041213/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (56831/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (56831/4096) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19696123709226378527/2048000000000000000) := imul_nn (4921691555559278907/512000000000000000) (19696123709226378527/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (872683/262144) (874005/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (661/262144) (by norm_num) hx2
  have hc2r : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815344079/10000000000) := cos_encl2 _ (6823/2048) (isub (-9824897049/10000000000) (-9815344079/10000000000) (imul_py (-4910068087/5000000000) (-4910052477/5000000000) pt106.1 hd2.1 (by norm_num)) (imul_nx (-38087/80000000) (38087/80000000) pt106.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1863333417/10000000000) := sin_encl2 _ (6823/2048) (iadd (-1912862661/10000000000) (-1863333417/10000000000) (imul_py (-1888101041/10000000000) (-1888095037/10000000000) pt106.2 hd2.1 (by norm_num)) (imul_nx (-1238081/500000000) (1238081/500000000) pt106.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9815344079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1863333417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3399193759/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1688773673/2500000000) := imul_px (-3399193759/5000000000) (-1688773673/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-661807527/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1282379259/10000000000) := imul_px (-661807527/5000000000) (-1282379259/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1600806241/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (811226327/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-661807527/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1282379259/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp110 rp111 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62435234977347882169/4096000000000000000) := imul_nn (7800696555681297389/512000000000000000) (62435234977347882169/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2798747/1048576) (2806629/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (3941/1048576) (by norm_num) hx3
  have hc3r : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2226083753/2500000000) := cos_encl2 _ (2737/1024) (isub (-446917823/500000000) (-2226083753/2500000000) (imul_py (-4460688621/5000000000) (-892131423/1000000000) pt109.1 hd3.1 (by norm_num)) (imul_px (-8489609/5000000000) (8489609/5000000000) pt109.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4551165613/10000000000) := sin_encl2 _ (2737/1024) (iadd (89681459/200000000) (4551165613/10000000000) (imul_nn (4517603327/10000000000) (1129408809/2500000000) pt109.2 hd3.1 (by norm_num)) (imul_nx (-33530377/10000000000) (33530377/10000000000) pt109.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2226083753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4551165613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4986400167/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2462482657/5000000000) := imul_px (-4986400167/10000000000) (-2462482657/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2480129477/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (634734503/2500000000) := imul_nn (2480129477/10000000000) (634734503/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-356957537/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-840030003/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1156514423/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1256558753/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939224741842752409/204800000000000000) := imul_nn (9843383111125161279/512000000000000000) (3939224741842752409/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (394053/1048576) (403643/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (779/2048) (4795/1048576) (by norm_num) hx4
  have hc4r : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9302246717/10000000000) := cos_encl2 _ (779/2048) (isub (9268194707/10000000000) (9302246717/10000000000) (imul_nn (928517217/1000000000) (4642634627/5000000000) pt112.1 hd4.1 (by norm_num)) (imul_px (-16977463/10000000000) (16977463/10000000000) pt112.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (375511097/1000000000) := sin_encl2 _ (779/2048) (iadd (3670151523/10000000000) (375511097/1000000000) (imul_nn (3712611837/10000000000) (116020333/312500000) pt112.2 hd4.1 (by norm_num)) (imul_px (-21230157/5000000000) (21230157/5000000000) pt112.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9302246717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (375511097/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1097455831/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4453932351/10000000000) := imul_nn (1097455831/2500000000) (4453932351/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (869172329/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1797953843/10000000000) := imul_nn (869172329/5000000000) (1797953843/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2605035639/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (554774469/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2894859081/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (763628149/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9146596600159291669/409600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (9146596600159291669/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (909683/262144) (912525/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3559/1024) (1421/262144) (by norm_num) hx5
  have hc5r : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714749643/5000000000) := cos_encl2 _ (3559/1024) (isub (-4732589039/5000000000) (-4714749643/5000000000) (imul_py (-9447408083/10000000000) (-9447269281/10000000000) pt115.1 hd5.1 (by norm_num)) (imul_nx (-3553999/2000000000) (3553999/2000000000) pt115.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1613461459/5000000000) := sin_encl2 _ (3559/1024) (iadd (-1664696963/5000000000) (-1613461459/5000000000) (imul_py (-409772813/1250000000) (-163906717/500000000) pt115.2 hd5.1 (by norm_num)) (imul_nx (-25605711/5000000000) (25605711/5000000000) pt115.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714749643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1613461459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4025326437/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3960043639/10000000000) := imul_px (-4025326437/10000000000) (-3960043639/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1415916033/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-677594599/5000000000) := imul_px (-1415916033/10000000000) (-677594599/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-710145399/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-593085647/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (184867881/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (849661699/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp119 rp120 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20365496479150034659/819200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (20365496479150034659/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (393931/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6149/1024) (395/65536) (by norm_num) hx6
  have hc6r : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9631789903/10000000000) := cos_encl2 _ (6149/1024) (isub (9598498821/10000000000) (9631789903/10000000000) (imul_nn (9615057037/10000000000) (9615231687/10000000000) pt118.1 hd6.1 (by norm_num)) (imul_nx (-2069777/1250000000) (2069777/1250000000) pt118.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268923551/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1402595839/5000000000) (-268923551/1000000000) (imul_py (-549447709/2000000000) (-2747188643/10000000000) pt118.2 hd6.1 (by norm_num)) (imul_px (-57953133/10000000000) (57953133/10000000000) pt118.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9631789903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-268923551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (913420967/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3718042343/10000000000) := imul_nn (913420967/2500000000) (3718042343/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1082853919/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1023661781/10000000000) := imul_px (-1082853919/10000000000) (-1023661781/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (223339307/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2531871049/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (396089129/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (675661617/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27647004920253282381/1024000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (27647004920253282381/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (971733/524288) (978475/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3809/2048) (3371/524288) (by norm_num) hx7
  have hc7r : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2788892163/10000000000) := cos_encl2 _ (3809/2048) (isub (-116488369/400000000) (-2788892163/10000000000) (imul_py (-712645039/2500000000) (-178157577/625000000) pt121.1 hd7.1 (by norm_num)) (imul_px (-61629069/10000000000) (61629069/10000000000) pt121.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801715473/5000000000) := sin_encl2 _ (3809/2048) (iadd (9566576223/10000000000) (4801715473/5000000000) (imul_nn (239622613/250000000) (9585102649/10000000000) pt121.2 hd7.1 (by norm_num)) (imul_nx (-18328297/10000000000) (18328297/10000000000) pt121.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2788892163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4801715473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1035772539/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-244236659/2500000000) := imul_px (-1035772539/10000000000) (-244236659/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1675581901/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3415609689/10000000000) := imul_nn (1675581901/5000000000) (3415609689/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1197620531/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1554924413/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3747252931/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2045635653/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp125 rp126 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118176742255257396137/4096000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (118176742255257396137/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3884785/1048576) (3899663/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3801/1024) (7439/1048576) (by norm_num) hx8
  have hc8r : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2094690077/2500000000) := cos_encl2 _ (3801/1024) (isub (-8455577653/10000000000) (-2094690077/2500000000) (imul_py (-2104318723/2500000000) (-8417063069/10000000000) pt124.1 hd8.1 (by norm_num)) (imul_nx (-38302761/10000000000) (38302761/10000000000) pt124.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5339174911/10000000000) := sin_encl2 _ (3801/1024) (iadd (-682342691/1250000000) (-5339174911/10000000000) (imul_py (-2699513077/5000000000) (-1079778057/2000000000) pt124.2 hd8.1 (by norm_num)) (imul_nx (-29857687/5000000000) (29857687/5000000000) pt124.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2094690077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5339174911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2801411671/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1365612973/5000000000) := imul_px (-2801411671/10000000000) (-1365612973/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-56516623/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-217551471/1250000000) := imul_px (-56516623/312500000) (-217551471/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-80189557/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1176301533/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (387744199/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1175429769/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp128 rp129 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124870469954645355241/4096000000000000000) := imul_nn (7800696555684592021/256000000000000000) (124870469954645355241/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399515/262144) (1403429/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10949/2048) (1957/262144) (by norm_num) hx9
  have hc9r : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (747785509/1250000000) := cos_encl2 _ (10949/2048) (isub (2930905013/5000000000) (747785509/1250000000) (imul_nn (740245567/1250000000) (2961064781/5000000000) pt127.1 hd9.1 (by norm_num)) (imul_nx (-6015451/1000000000) (6015451/1000000000) pt127.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8013379547/10000000000) := sin_encl2 _ (10949/2048) (iadd (-506376611/625000000) (-8013379547/10000000000) (imul_py (-8057814931/10000000000) (-1007198799/1250000000) pt127.2 hd9.1 (by norm_num)) (imul_px (-8842169/2000000000) (8842169/2000000000) pt127.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (747785509/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8013379547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1793226783/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (465442327/2500000000) := imul_nn (1793226783/10000000000) (465442327/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-31518277/125000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-153214267/625000000) := imul_px (-31518277/125000000) (-153214267/625000000) hp9 hs9 (by norm_num)
  have hS9 : (189435643/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (27418711/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-116548233/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-50284367/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp131 rp132 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65429106709997660739/2048000000000000000) := imul_nn (3269901090559515511/102400000000000000) (65429106709997660739/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135449/262144) (139495/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (537/1024) (2023/262144) (by norm_num) hx10
  have hc10r : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (543425929/625000000) := cos_encl2 _ (537/1024) (isub (8617276831/10000000000) (543425929/625000000) (imul_nn (8655916969/10000000000) (4328087363/5000000000) pt130.1 hd10.1 (by norm_num)) (imul_px (-19320069/5000000000) (19320069/5000000000) pt130.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536929889/5000000000) := sin_encl2 _ (537/1024) (iadd (988021797/2000000000) (2536929889/5000000000) (imul_nn (5006909833/10000000000) (500705893/1000000000) pt130.2 hd10.1 (by norm_num)) (imul_px (-4175053/625000000) (4175053/625000000) pt130.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (543425929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2536929889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2490619297/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (319830983/1250000000) := imul_nn (2490619297/10000000000) (319830983/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (57112849/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1493099127/10000000000) := imul_nn (57112849/400000000) (1493099127/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (134002747/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3244115639/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (42254003/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1392530393/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp134 rp135 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136274786248454915553/4096000000000000000) := imul_nn (17026255384498180117/512000000000000000) (136274786248454915553/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (963689/524288) (972183/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/2048) (4247/524288) (by norm_num) hx11
  have hc11r : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1320614817/5000000000) := cos_encl2 _ (3781/2048) (isub (-349653019/1250000000) (-1320614817/5000000000) (imul_py (-1359635751/5000000000) (-679795571/2500000000) pt133.1 hd11.1 (by norm_num)) (imul_px (-1559053/200000000) (1559053/200000000) pt133.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4822602943/5000000000) := sin_encl2 _ (3781/2048) (iadd (600052199/625000000) (4822602943/5000000000) (imul_nn (962286267/1000000000) (12028973/12500000) pt133.2 hd11.1 (by norm_num)) (imul_nx (-11013743/5000000000) (11013743/5000000000) pt133.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1320614817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4822602943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-782505921/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-725153901/10000000000) := imul_px (-782505921/10000000000) (-725153901/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2635924949/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1349092941/5000000000) := imul_nn (2635924949/10000000000) (1349092941/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1897549019/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1259480869/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3481005009/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (163628651/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp137 rp138 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141219729814152578083/4096000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (141219729814152578083/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (99775/32768) (100321/32768) hx12r (by norm_num)
  have hd12 := dtrig _ (6253/2048) (273/32768) (by norm_num) hx12
  have hc12r : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244160079/1250000000) := cos_encl2 _ (6253/2048) (isub (-1246041489/1250000000) (-1244160079/1250000000) (imul_py (-4980489561/5000000000) (-4980316711/5000000000) pt136.1 hd12.1 (by norm_num)) (imul_px (-735279/1000000000) (735279/1000000000) pt136.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30173067/312500000) := sin_encl2 _ (6253/2048) (iadd (31981269/400000000) (30173067/312500000) (imul_nn (882519619/10000000000) (3530201/40000000) pt136.2 hd12.1 (by norm_num)) (imul_nx (-41493947/5000000000) (41493947/5000000000) pt136.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1244160079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30173067/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2662610737/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1303736611/5000000000) := imul_px (-2662610737/10000000000) (-1303736611/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (209454313/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (5158039/200000000) := imul_nn (209454313/10000000000) (5158039/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-382530859/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-22127871/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1845229661/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (173944729/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp140 rp141 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14576863693394735933/409600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (14576863693394735933/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (544607/131072) (546849/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8527/2048) (1121/131072) (by norm_num) hx13
  have hc13r : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642950981/1250000000) := cos_encl2 _ (8527/2048) (isub (-5289729703/10000000000) (-642950981/1250000000) (imul_py (-5216764173/10000000000) (-2608286689/5000000000) pt139.1 hd13.1 (by norm_num)) (imul_nx (-7296553/1000000000) (7296553/1000000000) pt139.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697301131/2000000000) := sin_encl2 _ (8527/2048) (iadd (-1715210193/2000000000) (-1697301131/2000000000) (imul_py (-8531434321/10000000000) (-8531122299/10000000000) pt139.2 hd13.1 (by norm_num)) (imul_nx (-11154161/2500000000) (11154161/2500000000) pt139.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-642950981/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697301131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1354101977/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-80660797/625000000) := imul_px (-1354101977/10000000000) (-80660797/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-2195357461/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-532333203/2500000000) := imul_px (-2195357461/10000000000) (-532333203/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-423832739/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-344771059/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1495101861/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2219285413/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp143 rp144 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18747533387426941789/512000000000000000) := imul_nn (468465664223161979/12800000000000000) (18747533387426941789/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1363369/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10633/2048) (2345/262144) (by norm_num) hx14
  have hc14r : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (469277169/1000000000) := cos_encl2 _ (10633/2048) (isub (4533854629/10000000000) (469277169/1000000000) (imul_nn (2306610433/5000000000) (4613405453/10000000000) pt142.1 hd14.1 (by norm_num)) (imul_nx (-79366237/10000000000) (79366237/10000000000) pt142.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2207651841/2500000000) := sin_encl2 _ (10633/2048) (iadd (-1782700093/2000000000) (-2207651841/2500000000) (imul_py (-8872231407/10000000000) (-4435938211/5000000000) pt142.2 hd14.1 (by norm_num)) (imul_px (-20634529/5000000000) (20634529/5000000000) pt142.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (469277169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2207651841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1093031609/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1154912691/10000000000) := imul_nn (1093031609/10000000000) (1154912691/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-43873069/200000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-85156087/400000000) := imul_px (-43873069/200000000) (-85156087/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-513066043/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-44834309/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-698551589/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (45191619/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp146 rp147 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (601176566323791029/16000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (601176566323791029/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6457233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12593/2048) (9617/1048576) (by norm_num) hx15
  have hc15r : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480570959/2500000000) := cos_encl2 _ (12593/2048) (isub (9897313771/10000000000) (2480570959/2500000000) (imul_nn (1981918081/2000000000) (4955003601/5000000000) pt145.1 hd15.1 (by norm_num)) (imul_nx (-6138317/5000000000) (6138317/5000000000) pt145.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436757/19531250) := sin_encl2 _ (12593/2048) (iadd (-1429454867/10000000000) (-2436757/19531250) (imul_py (-10708523/80000000) (-334627269/2500000000) pt145.2 hd15.1 (by norm_num)) (imul_px (-22722373/2500000000) (22722373/2500000000) pt145.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2480570959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2436757/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2298954689/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2354037891/10000000000) := imul_nn (2298954689/10000000000) (2354037891/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-339134717/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-144898957/5000000000) := imul_px (-339134717/10000000000) (-144898957/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1272822603/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1064933173/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-518843153/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-49853669/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp149 rp150 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39392247418414964439/1024000000000000000) := imul_nn (19686766222256897621/512000000000000000) (39392247418414964439/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (394053/524288) (403643/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (779/1024) (4795/524288) (by norm_num) hx16
  have hc16r : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1826575287/2500000000) := cos_encl2 _ (779/1024) (isub (448742873/625000000) (1826575287/2500000000) (imul_nn (7242942093/10000000000) (7243245023/10000000000) pt148.1 hd16.1 (by norm_num)) (imul_px (-504449/80000000) (504449/80000000) pt148.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (435052313/625000000) := sin_encl2 _ (779/1024) (iadd (1365611807/2000000000) (435052313/625000000) (imul_nn (6894303847/10000000000) (1723648049/2500000000) pt148.2 hd16.1 (by norm_num)) (imul_px (-16561203/2500000000) (16561203/2500000000) pt148.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1826575287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (435052313/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (805362323/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (837488957/5000000000) := imul_nn (805362323/5000000000) (837488957/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1531796329/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (199472483/1250000000) := imul_nn (1531796329/10000000000) (199472483/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (2883547249/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (190242213/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (494110023/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (349091297/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp152 rp153 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161014347556109675241/4096000000000000000) := imul_nn (10058615674732243619/256000000000000000) (161014347556109675241/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (834711/524288) (844649/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (205/128) (4969/524288) (by norm_num) hx17
  have hc17r : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-212868079/10000000000) := cos_encl2 _ (205/128) (isub (-804689/20000000) (-212868079/10000000000) (imul_py (-153806599/5000000000) (-307599381/10000000000) pt151.1 hd17.1 (by norm_num)) (imul_px (-47365651/5000000000) (47365651/5000000000) pt151.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998183027/10000000000) := sin_encl2 _ (205/128) (iadd (9757718/9765625) (9998183027/10000000000) (imul_nn (624676167/625000000) (9995267587/10000000000) pt151.2 hd17.1 (by norm_num)) (imul_nx (-36443/125000000) (36443/125000000) pt151.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-212868079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9998183027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-89314581/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-23109541/5000000000) := imul_px (-89314581/10000000000) (-23109541/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2169496739/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (110972503/500000000) := imul_nn (2169496739/10000000000) (110972503/500000000) hp17 hs17 (by norm_num)
  have hS17 : (698558167/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1879312589/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1331803381/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (225988453/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp155 rp156 h1 h2
  have hx18r : (5130771166733759503/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8213135868652390843/204800000000000000) := imul_nn (5130771166733759503/128000000000000000) (8213135868652390843/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (156301/65536) (157555/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (613/256) (627/65536) (by norm_num) hx18
  have hc18r : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7271543731/10000000000) := cos_encl2 _ (613/256) (isub (-925236981/1250000000) (-7271543731/10000000000) (imul_py (-7336887681/10000000000) (-3668275949/5000000000) pt154.1 hd18.1 (by norm_num)) (imul_px (-65008167/10000000000) (65008167/10000000000) pt154.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (429065671/625000000) := sin_encl2 _ (613/256) (iadd (6724351923/10000000000) (429065671/625000000) (imul_nn (6794545841/10000000000) (3397428409/5000000000) pt154.2 hd18.1 (by norm_num)) (imul_nx (-35096959/5000000000) (35096959/5000000000) pt154.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7271543731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (429065671/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-796984253/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-306186431/2000000000) := imul_px (-796984253/5000000000) (-306186431/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (353931949/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (147836107/1000000000) := imul_nn (353931949/2500000000) (147836107/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (600132081/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2227693023/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2039667279/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2547088159/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-208846221/2000000000) (-276623381/5000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (14143220229/2500000000) (70680452717/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-7172858277/2500000000) (-2755677879/1000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (26837216703/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (8514085433/2000000000) := iadd (26837216703/10000000000) (8514085433/2000000000) (iadd (55528649811/10000000000) (14025441191/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4161365079/2500000000) (3863587103/1250000000) hT hS18 (by norm_num)
  have f2 := imul_py (-47757903/200000000) (-29379973/156250000) hM hI18 (by norm_num)
  have f3 := icmul (3185387541/1250000000) (1330524963/500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-252647521/312500000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (3906745823/5000000000) := isub (-252647521/312500000) (3906745823/5000000000) (isub (4631444647/2500000000) (16648295987/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (17641601/250000000) (373586369/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (9816772671/5000000000) (20511898919/10000000000) hT hi18 (by norm_num)
  have hY := iadd (10169604691/5000000000) (21259071657/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22115923869/10000000000) (-10615609147/5000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-86622719/1250000000) (-65256203/1000000000) hM hi18 (by norm_num)
  have hYI := isub (-21463361839/10000000000) (-10269118271/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-963807678521/5000000000) (-240713559389/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (8667602539/10000000000) (1354956627/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (29481290257/1000000000) (307255817081/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (1227096583/10000000000) (200311513/1250000000) hwi hi18 (by norm_num)
  have hZ := iadd (296039999153/10000000000) (61771661837/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1727806553/10000000000) (-1326951143/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-284971150179/10000000000) (-3407848769/125000000) hw hi18 (by norm_num)
  have hZI := isub (270900094967/10000000000) (70911049759/2500000000) g3 g4 (by norm_num)
  have hPR2 : (703129457/400000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (16915361027/5000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (687712941/2000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (3971668031/2000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (703129457/400000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (687712941/2000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (17/32) (69/128) (56831/4096) (1806453/8388608) (703129457/400000000) (687712941/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (56831/4096) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56831/4096) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (19696123709174662317/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (19696123709174662317/2048000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3496017/1048576) (3500975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6833/2048) (2479/1048576) (by norm_num) hx2
  have hc2r : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961239081/2000000000) := cos_encl2 _ (6833/2048) (isub (-490768849/500000000) (-1961239081/2000000000) (imul_py (-4905399951/5000000000) (-9810772483/10000000000) pt157.1 hd2.1 (by norm_num)) (imul_nx (-2288539/5000000000) (2288539/5000000000) pt157.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956414263/5000000000) := sin_encl2 _ (6833/2048) (iadd (-979611257/5000000000) (-956414263/5000000000) (imul_py (-968014113/5000000000) (-968011407/5000000000) pt157.2 hd2.1 (by norm_num)) (imul_nx (-1449643/625000000) (1449643/625000000) pt157.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961239081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-956414263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3395900029/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6748798411/10000000000) := imul_px (-3395900029/5000000000) (-6748798411/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1355693991/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-52657707/400000000) := imul_px (-1355693991/10000000000) (-52657707/400000000) hp2 hs2 (by norm_num)
  have hS2 : (1604099971/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3251201589/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1355693991/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-52657707/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp110 rp111 h1 h2
  have hx3r : (31217617488622196459/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (31217617488622196459/2048000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1403257/524288) (1407111/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5489/2048) (1927/524288) (by norm_num) hx3
  have hc3r : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8937801537/10000000000) := cos_encl2 _ (5489/2048) (isub (-1121323699/1250000000) (-8937801537/10000000000) (imul_py (-4477112903/5000000000) (-8954165323/10000000000) pt158.1 hd3.1 (by norm_num)) (imul_px (-8181893/5000000000) (8181893/5000000000) pt158.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4485083437/10000000000) := sin_encl2 _ (5489/2048) (iadd (4419231549/10000000000) (4485083437/10000000000) (imul_nn (556517807/1250000000) (445217253/1000000000) pt158.2 hd3.1 (by norm_num)) (imul_nx (-32910907/10000000000) (32910907/10000000000) pt158.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8937801537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4485083437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2502190959/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1235868891/2500000000) := imul_px (-2502190959/5000000000) (-1235868891/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2444265861/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2502073049/10000000000) := imul_nn (2444265861/10000000000) (2502073049/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-224522747/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-67690959/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (108857187/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (592815187/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (39392247418375751049/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (39392247418375751049/2048000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (100909/262144) (103379/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (399/1024) (1235/262144) (by norm_num) hx4
  have hc4r : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4634161279/5000000000) := cos_encl2 _ (399/1024) (isub (4616214019/5000000000) (4634161279/5000000000) (imul_nn (9250323969/10000000000) (9250426627/10000000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-17895931/10000000000) (17895931/10000000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3842212441/10000000000) := sin_encl2 _ (399/1024) (iadd (234688123/625000000) (3842212441/10000000000) (imul_nn (1899295063/5000000000) (3798632283/10000000000) pt159.2 hd4.1 (by norm_num)) (imul_px (-21790079/5000000000) (21790079/5000000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4634161279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3842212441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2186441331/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4437689403/10000000000) := imul_nn (2186441331/5000000000) (4437689403/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (889268669/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1839658183/10000000000) := imul_nn (889268669/5000000000) (1839658183/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1288350343/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (686353857/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (358388651/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3025288557/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5r : (91465966001489313777/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (91465966001489313777/4096000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3650093/1048576) (3661267/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1785/512) (5587/1048576) (by norm_num) hx5
  have hc5r : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393508769/10000000000) := cos_encl2 _ (1785/512) (isub (-4714827641/5000000000) (-9393508769/10000000000) (imul_py (-1176456103/1250000000) (-9411515227/10000000000) pt160.1 hd5.1 (by norm_num)) (imul_nx (-9003229/5000000000) (9003229/5000000000) pt160.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832320581/2500000000) := sin_encl2 _ (1785/512) (iadd (-1714812093/5000000000) (-832320581/2500000000) (imul_py (-3379477241/10000000000) (-3379429269/10000000000) pt160.2 hd5.1 (by norm_num)) (imul_nx (-10029389/2000000000) (10029389/2000000000) pt160.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9393508769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-832320581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2005109697/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3944928943/10000000000) := imul_px (-2005109697/5000000000) (-3944928943/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-729270849/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-174772049/1250000000) := imul_px (-729270849/5000000000) (-174772049/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-358379677/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-239902703/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (140856751/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (325422433/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp119 rp120 h1 h2
  have hx6r : (101827482395646513551/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (101827482395646513551/4096000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6302641/1048576) (6315087/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6161/1024) (6223/1048576) (by norm_num) hx6
  have hc6r : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9662399193/10000000000) := cos_encl2 _ (6161/1024) (isub (2407740197/2500000000) (9662399193/10000000000) (imul_nn (1205824381/1250000000) (9646764933/10000000000) pt161.1 hd6.1 (by norm_num)) (imul_nx (-781713/500000000) (781713/500000000) pt161.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1288538397/5000000000) := sin_encl2 _ (6161/1024) (iadd (-672906199/2500000000) (-1288538397/5000000000) (imul_py (-329296749/1250000000) (-1317163799/5000000000) pt161.2 hd6.1 (by norm_num)) (imul_px (-14312701/2500000000) (14312701/2500000000) pt161.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9662399193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1288538397/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (458255071/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1864929037/5000000000) := imul_nn (458255071/1250000000) (1864929037/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1039015081/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-980968387/10000000000) := imul_px (-1039015081/10000000000) (-980968387/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (111626093/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2530344559/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (369552429/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (323071889/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7r : (110588019680909412949/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (110588019680909412949/4096000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (61145/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3835/2048) (215/32768) (by norm_num) hx7
  have hc7r : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1454660523/5000000000) := cos_encl2 _ (3835/2048) (isub (-3034681077/10000000000) (-1454660523/5000000000) (imul_py (-2972033049/10000000000) (-1485984537/5000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-15662007/2500000000) (15662007/2500000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (597977659/625000000) := sin_encl2 _ (3835/2048) (iadd (9528436339/10000000000) (597977659/625000000) (imul_nn (4773968339/5000000000) (1909628441/2000000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-19500339/10000000000) (19500339/10000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1454660523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (597977659/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1079331559/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-40765311/400000000) := imul_px (-1079331559/10000000000) (-40765311/400000000) hp7 hc7 (by norm_num)
  have hi7 : (3337803431/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3402880987/10000000000) := imul_nn (3337803431/10000000000) (3402880987/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1153190301/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (188901473/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (185367793/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (809804953/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp125 rp126 h1 h2
  have hx8r : (118176742255153622731/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (118176742255153622731/4096000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3899653/1048576) (3914491/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7631/2048) (7419/1048576) (by norm_num) hx8
  have hc8r : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300734551/10000000000) := cos_encl2 _ (7631/2048) (isub (-2094755441/2500000000) (-8300734551/10000000000) (imul_py (-8339982533/10000000000) (-4169886891/5000000000) pt163.1 hd8.1 (by norm_num)) (imul_nx (-39039231/10000000000) (39039231/10000000000) pt163.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5458524759/10000000000) := sin_encl2 _ (7631/2048) (iadd (-1394169697/2500000000) (-5458524759/10000000000) (imul_py (-1379417707/2500000000) (-5517532719/10000000000) pt163.2 hd8.1 (by norm_num)) (imul_nx (-1475199/250000000) (1475199/250000000) pt163.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300734551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5458524759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2776047991/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-676447969/2500000000) := imul_px (-2776047991/10000000000) (-676447969/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1847605649/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1779316259/10000000000) := imul_px (-1847605649/10000000000) (-1779316259/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-162285769/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-298645023/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1859750211/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1134854253/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp128 rp129 h1 h2
  have hx9r : (31217617488635381251/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (31217617488635381251/1024000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1403257/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5489/1024) (1927/262144) (by norm_num) hx9
  have hc9r : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (380890123/625000000) := cos_encl2 _ (5489/1024) (isub (597685887/1000000000) (380890123/625000000) (imul_nn (6035468883/10000000000) (1207126391/2000000000) pt164.1 hd9.1 (by norm_num)) (imul_nx (-58610013/10000000000) (58610013/10000000000) pt164.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7928568753/10000000000) := sin_encl2 _ (5489/1024) (iadd (-8017519089/10000000000) (-7928568753/10000000000) (imul_py (-7973151631/10000000000) (-7972936211/10000000000) pt164.2 hd9.1 (by norm_num)) (imul_px (-22183729/5000000000) (22183729/5000000000) pt164.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (380890123/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7928568753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1828422169/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1896612149/10000000000) := imul_nn (1828422169/10000000000) (1896612149/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1247581257/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2425483217/10000000000) := imul_px (-1247581257/5000000000) (-2425483217/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (205564479/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (702032057/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-635412303/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-155774711/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp131 rp132 h1 h2
  have hx10r : (13085821341989143441/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (13085821341989143441/409600000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (34857/65536) (35863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1105/2048) (503/65536) (by norm_num) hx10
  have hc10r : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (269338337/312500000) := cos_encl2 _ (1105/2048) (isub (2134927901/2500000000) (269338337/312500000) (imul_nn (2144785711/2500000000) (1072424443/1250000000) pt165.1 hd10.1 (by norm_num)) (imul_px (-985781/250000000) (985781/250000000) pt165.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601677369/5000000000) := sin_encl2 _ (1105/2048) (iadd (126787669/250000000) (2601677369/5000000000) (imul_nn (321084693/625000000) (513750641/1000000000) pt165.2 hd10.1 (by norm_num)) (imul_px (-8231041/1250000000) (8231041/1250000000) pt165.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (269338337/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2601677369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2468200909/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (634071659/2500000000) := imul_nn (2468200909/10000000000) (634071659/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1465798633/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1531205977/10000000000) := imul_nn (1465798633/10000000000) (1531205977/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (668441347/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3238318693/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (83038633/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (687715633/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp134 rp135 h1 h2
  have hx11r : (68137393124175485827/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (68137393124175485827/2048000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1944355/1048576) (1961181/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1907/1024) (8413/1048576) (by norm_num) hx11
  have hc11r : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2797032539/10000000000) := cos_encl2 _ (1907/1024) (isub (-2950820491/10000000000) (-2797032539/10000000000) (imul_py (-2873972767/10000000000) (-2873880263/10000000000) pt166.1 hd11.1 (by norm_num)) (imul_px (-19211931/2500000000) (19211931/2500000000) pt166.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9601173303/10000000000) := sin_encl2 _ (1907/1024) (iadd (9554747743/10000000000) (9601173303/10000000000) (imul_nn (478890319/500000000) (4789057333/5000000000) pt166.2 hd11.1 (by norm_num)) (imul_nx (-23058637/10000000000) (23058637/10000000000) pt166.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2797032539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9601173303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-412736767/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-383964921/5000000000) := imul_px (-412736767/5000000000) (-383964921/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2623271567/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1342934021/5000000000) := imul_nn (2623271567/10000000000) (1342934021/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (924145927/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2470388851/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3453657897/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1015324827/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp137 rp138 h1 h2
  have hx12r : (141219729814048577353/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (141219729814048577353/4096000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802565/262144) (806907/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6287/2048) (2171/262144) (by norm_num) hx12
  have hc12r : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9967976907/10000000000) := cos_encl2 _ (6287/2048) (isub (-9980196063/10000000000) (-9967976907/10000000000) (imul_py (-9974257511/10000000000) (-9973915459/10000000000) pt167.1 hd12.1 (by norm_num)) (imul_px (-742319/1250000000) (742319/1250000000) pt167.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (99959037/1250000000) := sin_encl2 _ (6287/2048) (iadd (158609983/2500000000) (99959037/1250000000) (imul_nn (358521909/5000000000) (71706841/1000000000) pt167.2 hd12.1 (by norm_num)) (imul_nx (-41301943/5000000000) (41301943/5000000000) pt167.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9967976907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (99959037/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1332889867/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2611323223/10000000000) := imul_px (-1332889867/5000000000) (-2611323223/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (41551253/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (213598029/10000000000) := imul_nn (41551253/2500000000) (213598029/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-20437197/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-35233593/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3619862909/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4274897337/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp140 rp141 h1 h2
  have hx13r : (145768636933843301769/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (145768636933843301769/4096000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1093695/262144) (1098177/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4281/1024) (2241/262144) (by norm_num) hx13
  have hc13r : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15613559/31250000) := cos_encl2 _ (4281/1024) (isub (-5143893047/10000000000) (-15613559/31250000) (imul_py (-2535104299/5000000000) (-5070023329/10000000000) pt168.1 hd13.1 (by norm_num)) (imul_nx (-73684449/10000000000) (73684449/10000000000) pt168.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715135801/2000000000) := sin_encl2 _ (4281/1024) (iadd (-8662681717/10000000000) (-1715135801/2000000000) (imul_py (-8619337839/10000000000) (-8619022883/10000000000) pt168.2 hd13.1 (by norm_num)) (imul_nx (-21671939/5000000000) (21671939/5000000000) pt168.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-15613559/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1715135801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1316769691/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1253621779/10000000000) := imul_px (-1316769691/10000000000) (-1253621779/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1108766903/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1075853563/5000000000) := imul_px (-1108766903/5000000000) (-1075853563/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2134257571/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1394556151/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1402329103/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2123190211/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp143 rp144 h1 h2
  have hx14r : (1874753338741392749/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (1874753338741392749/51200000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2726411/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2667/512) (4597/524288) (by norm_num) hx14
  have hc14r : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2420719631/5000000000) := cos_encl2 _ (2667/512) (isub (4687076467/10000000000) (2420719631/5000000000) (imul_nn (2382083147/5000000000) (952869887/2000000000) pt169.1 hd14.1 (by norm_num)) (imul_nx (-77089827/10000000000) (77089827/10000000000) pt169.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749985103/10000000000) := sin_encl2 _ (2667/512) (iadd (-8833871479/10000000000) (-8749985103/10000000000) (imul_py (-4396048637/5000000000) (-2197939827/2500000000) pt169.2 hd14.1 (by norm_num)) (imul_px (-8354841/2000000000) (8354841/2000000000) pt169.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2420719631/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749985103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (564985333/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (74468779/625000000) := imul_nn (564985333/5000000000) (74468779/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-217405639/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2109465583/10000000000) := imul_px (-217405639/1000000000) (-2109465583/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-200857381/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-203055687/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-771727287/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (3431157/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp146 rp147 h1 h2
  have hx15r : (153901200978786332201/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (153901200978786332201/4096000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3228325/524288) (3237723/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12629/2048) (4699/524288) (by norm_num) hx15
  have hc15r : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9942438461/10000000000) := cos_encl2 _ (12629/2048) (isub (396846861/400000000) (9942438461/10000000000) (imul_nn (310362673/312500000) (198640089/200000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-10434011/10000000000) (10434011/10000000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-21502091/200000000) := sin_encl2 _ (12629/2048) (iadd (-626592549/5000000000) (-21502091/200000000) (imul_py (-291042051/2500000000) (-291030361/2500000000) pt170.2 hd15.1 (by norm_num)) (imul_px (-44508447/5000000000) (44508447/5000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9942438461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-21502091/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (9001939/39062500) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2358819527/10000000000) := imul_nn (9001939/39062500) (2358819527/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-14865757/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-124863003/5000000000) := imul_px (-14865757/500000000) (-124863003/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1300209479/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3368381/15625000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1069042427/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-118000689/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp149 rp150 h1 h2
  have hx16r : (78784494836777814851/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (78784494836777814851/2048000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (403415/524288) (413225/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1595/2048) (4905/524288) (by norm_num) hx16
  have hc16r : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (448951599/625000000) := cos_encl2 _ (1595/2048) (isub (3525740713/5000000000) (448951599/625000000) (imul_nn (3558598881/5000000000) (55605541/78125000) pt171.1 hd16.1 (by norm_num)) (imul_px (-4107271/625000000) (4107271/625000000) pt171.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3545453757/5000000000) := sin_encl2 _ (1595/2048) (iadd (1739355937/2500000000) (3545453757/5000000000) (imul_nn (7024011927/10000000000) (1404863867/2000000000) pt171.2 hd16.1 (by norm_num)) (imul_px (-66588179/10000000000) (66588179/10000000000) pt171.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (448951599/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3545453757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1581918567/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (16467627/100000000) := imul_nn (1581918567/10000000000) (16467627/100000000) hp16 hc16 (by norm_num)
  have hi16 : (1560817811/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1625598677/10000000000) := imul_nn (1560817811/10000000000) (1625598677/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1441064023/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (190126327/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (61471923/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1389597299/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp152 rp153 h1 h2
  have hx17r : (40253586889001347589/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (40253586889001347589/1024000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (422321/262144) (427343/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3319/2048) (2511/262144) (by norm_num) hx17
  have hc17r : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80438879/2000000000) := cos_encl2 _ (3319/2048) (isub (-593553741/10000000000) (-80438879/2000000000) (imul_py (-497885489/10000000000) (-497862647/10000000000) pt172.1 hd17.1 (by norm_num)) (imul_px (-23917063/2500000000) (23917063/2500000000) pt172.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992366911/10000000000) := sin_encl2 _ (3319/2048) (iadd (9982370523/10000000000) (9992366911/10000000000) (imul_nn (4993569811/5000000000) (2496899453/2500000000) pt172.2 hd17.1 (by norm_num)) (imul_nx (-4769099/10000000000) (4769099/10000000000) pt172.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-80438879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992366911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-13176023/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-87326649/10000000000) := imul_px (-13176023/1000000000) (-87326649/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (433485389/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (277269871/1250000000) := imul_nn (433485389/2000000000) (277269871/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (343795977/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3715199891/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2659202329/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3607756267/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp155 rp156 h1 h2
  have hx18r : (20532839671617934393/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4108518935262775937/102400000000000000) := imul_nn (20532839671617934393/512000000000000000) (4108518935262775937/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2520773/1048576) (2540859/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4943/2048) (10043/1048576) (by norm_num) hx18
  have hc18r : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1480174377/2000000000) := cos_encl2 _ (4943/2048) (isub (-1505734681/2000000000) (-1480174377/2000000000) (imul_py (-3732471921/5000000000) (-933075181/1250000000) pt173.1 hd18.1 (by norm_num)) (imul_px (-63729563/10000000000) (63729563/10000000000) pt173.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3362707263/5000000000) := sin_encl2 _ (4943/2048) (iadd (3291057291/5000000000) (3362707263/5000000000) (imul_nn (6653611957/10000000000) (6653917151/10000000000) pt173.2 hd18.1 (by norm_num)) (imul_nx (-571979/80000000) (571979/80000000) pt173.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1480174377/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3362707263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1621269543/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1558160573/10000000000) := imul_px (-1621269543/10000000000) (-1558160573/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1385781511/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (724145487/5000000000) := imul_nn (1385781511/10000000000) (724145487/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1129098273/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1078519659/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (25281149/62500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5056047241/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp175 rp176 h1 h2
  have hx19r : (167335411624954473669/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10463431967343524393/256000000000000000) := imul_nn (167335411624954473669/4096000000000000000) (10463431967343524393/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3307477/1048576) (3328043/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (405/128) (10283/1048576) (by norm_num) hx19
  have hc19r : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994791557/10000000000) := cos_encl2 _ (405/128) (isub (-9999678987/10000000000) (-9994791557/10000000000) (imul_py (-9997475637/10000000000) (-9996994907/10000000000) pt174.1 hd19.1 (by norm_num)) (imul_nx (-44067/200000000) (44067/200000000) pt174.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-126627177/10000000000) := sin_encl2 _ (405/128) (iadd (-80680283/2500000000) (-126627177/10000000000) (imul_py (-224679557/10000000000) (-14041797/625000000) pt174.2 hd19.1 (by norm_num)) (imul_nx (-3921663/400000000) (3921663/400000000) pt174.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9994791557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-126627177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2092418257/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1021916301/5000000000) := imul_px (-2092418257/10000000000) (-1021916301/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-67528927/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-25893961/10000000000) := imul_px (-67528927/10000000000) (-25893961/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-60207499/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (28301679/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3977454913/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (15719229/31250000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-53065649/10000000000) (451556243/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (55186215859/10000000000) (17456326611/2500000000) hT hI19 (by norm_num)
  have e3 := icmul (-39755946883/10000000000) (-19416409719/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (15377203327/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (31444043249/10000000000) := iadd (15377203327/10000000000) (31444043249/10000000000) (iadd (5513315021/1000000000) (70276862687/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13372179603/10000000000) (785730891/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-47157687/200000000) (-1833358123/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-1283049613/10000000000) (-491985259/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-11046836221/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1042479149/2000000000) := isub (-11046836221/10000000000) (1042479149/2000000000) (isub (-288470537/250000000) (982336533/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (942079089/10000000000) (490410529/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-937392513/10000000000) (-359272387/10000000000) hT hi19 (by norm_num)
  have hY := iadd (292911/625000000) (621548671/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7261396317/2500000000) (-2835767837/1000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (11935497/10000000000) (6330837/2000000000) hM hi19 (by norm_num)
  have hYI := isub (-29077239453/10000000000) (-28369613867/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-964722491503/5000000000) (-48188430801/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2167930603/2500000000) (10844802857/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (393956343641/10000000000) (25232536927/625000000) hw hr19 (by norm_num)
  have g2 := imul_px (-73233791/10000000000) (-5613631/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (7877662197/200000000) (100924534077/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-45383727/200000000) (-886177449/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (4991157391/10000000000) (13029334941/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-15298521291/10000000000) (-6763512289/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1679398649/1000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (16606152911/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1535435967/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (3944270189/2000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1679398649/1000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1535435967/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (17/32) (69/128) (28429/2048) (219413/1048576) (1679398649/1000000000) (1535435967/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (56831/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (56831/4096) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp177 rp178 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19696123709226378527/2048000000000000000) := imul_nn (4921691555559278907/512000000000000000) (19696123709226378527/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (872683/262144) (874005/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (661/262144) (by norm_num) hx2
  have hc2r : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815344079/10000000000) := cos_encl2 _ (6823/2048) (isub (-9824897049/10000000000) (-9815344079/10000000000) (imul_py (-4910068087/5000000000) (-4910052477/5000000000) pt106.1 hd2.1 (by norm_num)) (imul_nx (-38087/80000000) (38087/80000000) pt106.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1863333417/10000000000) := sin_encl2 _ (6823/2048) (iadd (-1912862661/10000000000) (-1863333417/10000000000) (imul_py (-1888101041/10000000000) (-1888095037/10000000000) pt106.2 hd2.1 (by norm_num)) (imul_nx (-1238081/500000000) (1238081/500000000) pt106.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9815344079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1863333417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1352334429/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3359306673/5000000000) := imul_px (-1352334429/2000000000) (-3359306673/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1316466739/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1275453683/10000000000) := imul_px (-1316466739/10000000000) (-1275453683/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (647665571/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1640693327/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1316466739/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1275453683/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp179 rp180 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62435234977347882169/4096000000000000000) := imul_nn (7800696555681297389/512000000000000000) (62435234977347882169/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2798747/1048576) (2806629/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (3941/1048576) (by norm_num) hx3
  have hc3r : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2226083753/2500000000) := cos_encl2 _ (2737/1024) (isub (-446917823/500000000) (-2226083753/2500000000) (imul_py (-4460688621/5000000000) (-892131423/1000000000) pt109.1 hd3.1 (by norm_num)) (imul_px (-8489609/5000000000) (8489609/5000000000) pt109.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4551165613/10000000000) := sin_encl2 _ (2737/1024) (iadd (89681459/200000000) (4551165613/10000000000) (imul_nn (4517603327/10000000000) (1129408809/2500000000) pt109.2 hd3.1 (by norm_num)) (imul_nx (-33530377/10000000000) (33530377/10000000000) pt109.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2226083753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4551165613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1235946289/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4882876061/10000000000) := imul_px (-1235946289/2500000000) (-4882876061/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (61473351/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1258619809/5000000000) := imul_nn (61473351/250000000) (1258619809/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1705457301/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1601489407/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1142467301/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (248357187/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp181 rp182 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939224741842752409/204800000000000000) := imul_nn (9843383111125161279/512000000000000000) (3939224741842752409/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (394053/1048576) (403643/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (779/2048) (4795/1048576) (by norm_num) hx4
  have hc4r : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9302246717/10000000000) := cos_encl2 _ (779/2048) (isub (9268194707/10000000000) (9302246717/10000000000) (imul_nn (928517217/1000000000) (4642634627/5000000000) pt112.1 hd4.1 (by norm_num)) (imul_px (-16977463/10000000000) (16977463/10000000000) pt112.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (375511097/1000000000) := sin_encl2 _ (779/2048) (iadd (3670151523/10000000000) (375511097/1000000000) (imul_nn (3712611837/10000000000) (116020333/312500000) pt112.2 hd4.1 (by norm_num)) (imul_px (-21230157/5000000000) (21230157/5000000000) pt112.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9302246717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (375511097/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4342536087/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2202977311/5000000000) := imul_nn (4342536087/10000000000) (2202977311/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (343923837/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1778586297/10000000000) := imul_nn (343923837/2000000000) (1778586297/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1318539393/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (560893043/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1431043243/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (377546529/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp183 rp184 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9146596600159291669/409600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (9146596600159291669/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (909683/262144) (912525/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3559/1024) (1421/262144) (by norm_num) hx5
  have hc5r : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714749643/5000000000) := cos_encl2 _ (3559/1024) (isub (-4732589039/5000000000) (-4714749643/5000000000) (imul_py (-9447408083/10000000000) (-9447269281/10000000000) pt115.1 hd5.1 (by norm_num)) (imul_nx (-3553999/2000000000) (3553999/2000000000) pt115.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1613461459/5000000000) := sin_encl2 _ (3559/1024) (iadd (-1664696963/5000000000) (-1613461459/5000000000) (imul_py (-409772813/1250000000) (-163906717/500000000) pt115.2 hd5.1 (by norm_num)) (imul_nx (-25605711/5000000000) (25605711/5000000000) pt115.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714749643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1613461459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-993757561/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3910562589/10000000000) := imul_px (-993757561/2500000000) (-3910562589/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-699112127/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-267651201/2000000000) := imul_px (-699112127/5000000000) (-267651201/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-668975729/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-553048687/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (182982779/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1682116227/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp185 rp186 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20365496479150034659/819200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (20365496479150034659/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (393931/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6149/1024) (395/65536) (by norm_num) hx6
  have hc6r : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9631789903/10000000000) := cos_encl2 _ (6149/1024) (isub (9598498821/10000000000) (9631789903/10000000000) (imul_nn (9615057037/10000000000) (9615231687/10000000000) pt118.1 hd6.1 (by norm_num)) (imul_nx (-2069777/1250000000) (2069777/1250000000) pt118.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268923551/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1402595839/5000000000) (-268923551/1000000000) (imul_py (-549447709/2000000000) (-2747188643/10000000000) pt118.2 hd6.1 (by norm_num)) (imul_px (-57953133/10000000000) (57953133/10000000000) pt118.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9631789903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-268923551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3602895493/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3666359043/10000000000) := imul_nn (3602895493/10000000000) (3666359043/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-533900759/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-504716137/5000000000) := imul_px (-533900759/5000000000) (-504716137/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (452988807/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2560261669/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (198030357/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (672683953/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp187 rp188 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27647004920253282381/1024000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (27647004920253282381/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (971733/524288) (978475/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3809/2048) (3371/524288) (by norm_num) hx7
  have hc7r : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2788892163/10000000000) := cos_encl2 _ (3809/2048) (isub (-116488369/400000000) (-2788892163/10000000000) (imul_py (-712645039/2500000000) (-178157577/625000000) pt121.1 hd7.1 (by norm_num)) (imul_px (-61629069/10000000000) (61629069/10000000000) pt121.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801715473/5000000000) := sin_encl2 _ (3809/2048) (iadd (9566576223/10000000000) (4801715473/5000000000) (imul_nn (239622613/250000000) (9585102649/10000000000) pt121.2 hd7.1 (by norm_num)) (imul_nx (-18328297/10000000000) (18328297/10000000000) pt121.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2788892163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4801715473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1020145371/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-481103553/5000000000) := imul_px (-1020145371/10000000000) (-481103553/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (82515091/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (841019211/2500000000) := imul_nn (82515091/250000000) (841019211/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (155599833/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1598054563/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1848332177/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4036760797/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp189 rp190 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118176742255257396137/4096000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (118176742255257396137/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3884785/1048576) (3899663/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3801/1024) (7439/1048576) (by norm_num) hx8
  have hc8r : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2094690077/2500000000) := cos_encl2 _ (3801/1024) (isub (-8455577653/10000000000) (-2094690077/2500000000) (imul_py (-2104318723/2500000000) (-8417063069/10000000000) pt124.1 hd8.1 (by norm_num)) (imul_nx (-38302761/10000000000) (38302761/10000000000) pt124.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5339174911/10000000000) := sin_encl2 _ (3801/1024) (iadd (-682342691/1250000000) (-5339174911/10000000000) (imul_py (-2699513077/5000000000) (-1079778057/2000000000) pt124.2 hd8.1 (by norm_num)) (imul_nx (-29857687/5000000000) (29857687/5000000000) pt124.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2094690077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5339174911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-275626863/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1343606837/5000000000) := imul_px (-275626863/1000000000) (-1343606837/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1779388547/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1712365947/10000000000) := imul_px (-1779388547/10000000000) (-1712365947/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-755734983/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1089159111/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1917275807/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (46487897/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp191 rp192 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124870469954645355241/4096000000000000000) := imul_nn (7800696555684592021/256000000000000000) (124870469954645355241/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399515/262144) (1403429/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10949/2048) (1957/262144) (by norm_num) hx9
  have hc9r : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (747785509/1250000000) := cos_encl2 _ (10949/2048) (isub (2930905013/5000000000) (747785509/1250000000) (imul_nn (740245567/1250000000) (2961064781/5000000000) pt127.1 hd9.1 (by norm_num)) (imul_nx (-6015451/1000000000) (6015451/1000000000) pt127.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8013379547/10000000000) := sin_encl2 _ (10949/2048) (iadd (-506376611/625000000) (-8013379547/10000000000) (imul_py (-8057814931/10000000000) (-1007198799/1250000000) pt127.2 hd9.1 (by norm_num)) (imul_px (-8842169/2000000000) (8842169/2000000000) pt127.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (747785509/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8013379547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (22033839/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (915041807/5000000000) := imul_nn (22033839/125000000) (915041807/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-619637267/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2409706409/10000000000) := imul_px (-619637267/2500000000) (-2409706409/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (125618577/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (740924503/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-561273261/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-85311559/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp193 rp194 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65429106709997660739/2048000000000000000) := imul_nn (3269901090559515511/102400000000000000) (65429106709997660739/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135449/262144) (139495/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (537/1024) (2023/262144) (by norm_num) hx10
  have hc10r : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (543425929/625000000) := cos_encl2 _ (537/1024) (isub (8617276831/10000000000) (543425929/625000000) (imul_nn (8655916969/10000000000) (4328087363/5000000000) pt130.1 hd10.1 (by norm_num)) (imul_px (-19320069/5000000000) (19320069/5000000000) pt130.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536929889/5000000000) := sin_encl2 _ (537/1024) (iadd (988021797/2000000000) (2536929889/5000000000) (imul_nn (5006909833/10000000000) (500705893/1000000000) pt130.2 hd10.1 (by norm_num)) (imul_px (-4175053/625000000) (4175053/625000000) pt130.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (543425929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2536929889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2446216007/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2513032417/10000000000) := imul_nn (2446216007/10000000000) (2513032417/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (56094629/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (146648023/1000000000) := imul_nn (56094629/400000000) (146648023/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2697453161/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (81348923/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (52568279/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1381168671/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp195 rp196 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136274786248454915553/4096000000000000000) := imul_nn (17026255384498180117/512000000000000000) (136274786248454915553/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (963689/524288) (972183/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/2048) (4247/524288) (by norm_num) hx11
  have hc11r : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1320614817/5000000000) := cos_encl2 _ (3781/2048) (isub (-349653019/1250000000) (-1320614817/5000000000) (imul_py (-1359635751/5000000000) (-679795571/2500000000) pt133.1 hd11.1 (by norm_num)) (imul_px (-1559053/200000000) (1559053/200000000) pt133.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4822602943/5000000000) := sin_encl2 _ (3781/2048) (iadd (600052199/625000000) (4822602943/5000000000) (imul_nn (962286267/1000000000) (12028973/12500000) pt133.2 hd11.1 (by norm_num)) (imul_nx (-11013743/5000000000) (11013743/5000000000) pt133.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1320614817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4822602943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-153596657/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-711695563/10000000000) := imul_px (-153596657/2000000000) (-711695563/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2587004067/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2648109873/10000000000) := imul_nn (2587004067/10000000000) (2648109873/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (482367469/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2542261357/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3428096531/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (251829909/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp197 rp198 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141219729814152578083/4096000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (141219729814152578083/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (99775/32768) (100321/32768) hx12r (by norm_num)
  have hd12 := dtrig _ (6253/2048) (273/32768) (by norm_num) hx12
  have hc12r : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244160079/1250000000) := cos_encl2 _ (6253/2048) (isub (-1246041489/1250000000) (-1244160079/1250000000) (imul_py (-4980489561/5000000000) (-4980316711/5000000000) pt136.1 hd12.1 (by norm_num)) (imul_px (-735279/1000000000) (735279/1000000000) pt136.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30173067/312500000) := sin_encl2 _ (6253/2048) (iadd (31981269/400000000) (30173067/312500000) (imul_nn (882519619/10000000000) (3530201/40000000) pt136.2 hd12.1 (by norm_num)) (imul_nx (-41493947/5000000000) (41493947/5000000000) pt136.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1244160079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30173067/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-652854799/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2557341417/10000000000) := imul_px (-652854799/2500000000) (-2557341417/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (102713651/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (252943509/10000000000) := imul_nn (102713651/5000000000) (252943509/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-17048733/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-754003/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3633523833/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4282222053/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp199 rp200 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14576863693394735933/409600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (14576863693394735933/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (544607/131072) (546849/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8527/2048) (1121/131072) (by norm_num) hx13
  have hc13r : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642950981/1250000000) := cos_encl2 _ (8527/2048) (isub (-5289729703/10000000000) (-642950981/1250000000) (imul_py (-5216764173/10000000000) (-2608286689/5000000000) pt139.1 hd13.1 (by norm_num)) (imul_nx (-7296553/1000000000) (7296553/1000000000) pt139.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697301131/2000000000) := sin_encl2 _ (8527/2048) (iadd (-1715210193/2000000000) (-1697301131/2000000000) (imul_py (-8531434321/10000000000) (-8531122299/10000000000) pt139.2 hd13.1 (by norm_num)) (imul_nx (-11154161/2500000000) (11154161/2500000000) pt139.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-642950981/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697301131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1327237483/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-632484393/5000000000) := imul_px (-1327237483/10000000000) (-632484393/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-215180301/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-417417699/2000000000) := imul_px (-215180301/1000000000) (-417417699/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2009186803/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-640024423/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1481720823/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1097566779/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp201 rp202 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18747533387426941789/512000000000000000) := imul_nn (468465664223161979/12800000000000000) (18747533387426941789/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1363369/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10633/2048) (2345/262144) (by norm_num) hx14
  have hc14r : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (469277169/1000000000) := cos_encl2 _ (10633/2048) (isub (4533854629/10000000000) (469277169/1000000000) (imul_nn (2306610433/5000000000) (4613405453/10000000000) pt142.1 hd14.1 (by norm_num)) (imul_nx (-79366237/10000000000) (79366237/10000000000) pt142.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2207651841/2500000000) := sin_encl2 _ (10633/2048) (iadd (-1782700093/2000000000) (-2207651841/2500000000) (imul_py (-8872231407/10000000000) (-4435938211/5000000000) pt142.2 hd14.1 (by norm_num)) (imul_px (-20634529/5000000000) (20634529/5000000000) pt142.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (469277169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2207651841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1070726369/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (565672541/5000000000) := imul_nn (1070726369/10000000000) (565672541/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2148888883/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2085458167/10000000000) := imul_px (-2148888883/10000000000) (-2085458167/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-469230217/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-37175941/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-33358403/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (109675391/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp203 rp204 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (601176566323791029/16000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (601176566323791029/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6457233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12593/2048) (9617/1048576) (by norm_num) hx15
  have hc15r : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480570959/2500000000) := cos_encl2 _ (12593/2048) (isub (9897313771/10000000000) (2480570959/2500000000) (imul_nn (1981918081/2000000000) (4955003601/5000000000) pt145.1 hd15.1 (by norm_num)) (imul_nx (-6138317/5000000000) (6138317/5000000000) pt145.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436757/19531250) := sin_encl2 _ (12593/2048) (iadd (-1429454867/10000000000) (-2436757/19531250) (imul_py (-10708523/80000000) (-334627269/2500000000) pt145.2 hd15.1 (by norm_num)) (imul_px (-22722373/2500000000) (22722373/2500000000) pt145.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2480570959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2436757/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2250827357/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2304757711/10000000000) := imul_nn (2250827357/10000000000) (2304757711/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-332035163/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-283731157/10000000000) := imul_px (-332035163/10000000000) (-283731157/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1312366923/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2156053947/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-999203223/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-87027883/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp205 rp206 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39392247418414964439/1024000000000000000) := imul_nn (19686766222256897621/512000000000000000) (39392247418414964439/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (394053/524288) (403643/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (779/1024) (4795/524288) (by norm_num) hx16
  have hc16r : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1826575287/2500000000) := cos_encl2 _ (779/1024) (isub (448742873/625000000) (1826575287/2500000000) (imul_nn (7242942093/10000000000) (7243245023/10000000000) pt148.1 hd16.1 (by norm_num)) (imul_px (-504449/80000000) (504449/80000000) pt148.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (435052313/625000000) := sin_encl2 _ (779/1024) (iadd (1365611807/2000000000) (435052313/625000000) (imul_nn (6894303847/10000000000) (1723648049/2500000000) pt148.2 hd16.1 (by norm_num)) (imul_px (-16561203/2500000000) (16561203/2500000000) pt148.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1826575287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (435052313/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1576210111/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1639086613/10000000000) := imul_nn (1576210111/10000000000) (1639086613/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1498973067/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (390396403/2500000000) := imul_nn (1498973067/10000000000) (390396403/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1444288517/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (47439257/125000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (124942461/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (693764923/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp207 rp208 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161014347556109675241/4096000000000000000) := imul_nn (10058615674732243619/256000000000000000) (161014347556109675241/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (834711/524288) (844649/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (205/128) (4969/524288) (by norm_num) hx17
  have hc17r : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-212868079/10000000000) := cos_encl2 _ (205/128) (isub (-804689/20000000) (-212868079/10000000000) (imul_py (-153806599/5000000000) (-307599381/10000000000) pt151.1 hd17.1 (by norm_num)) (imul_px (-47365651/5000000000) (47365651/5000000000) pt151.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998183027/10000000000) := sin_encl2 _ (205/128) (iadd (9757718/9765625) (9998183027/10000000000) (imul_nn (624676167/625000000) (9995267587/10000000000) pt151.2 hd17.1 (by norm_num)) (imul_nx (-36443/125000000) (36443/125000000) pt151.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-212868079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9998183027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-87359361/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-176591/39062500) := imul_px (-87359361/10000000000) (-176591/39062500) hp17 hc17 (by norm_num)
  have hi17 : (16578157/78125000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2170863223/10000000000) := imul_nn (16578157/78125000) (2170863223/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2801217673/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (234370829/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (131088697/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3558393069/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-3375947/19531250) (-634650879/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (18179595567/5000000000) (9874367017/2000000000) hT hI17 (by norm_num)
  have e3 := icmul (-1485109137/10000000000) (-3002047/39062500) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (33145597133/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (9466801859/2000000000) := iadd (33145597133/10000000000) (9466801859/2000000000) (iadd (3463070627/1000000000) (48102533327/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38847746263/10000000000) (52029408527/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-820098403/5000000000) (-296997829/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (281828669/78125000) (36904674791/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (782765697/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (17595535701/10000000000) := isub (782765697/2500000000) (17595535701/10000000000) (isub (40035737579/10000000000) (53669605333/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (5121139/2500000000) (20133603/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (1839268809/625000000) (3765024653/1250000000) hT hi17 (by norm_num)
  have hY := iadd (58897571/20000000) (3016046443/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-606044903/5000000000) (-626942197/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1000632267/10000000000) (-480766553/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-2505567/100000000) (37369007/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1927609253527/10000000000) (-1925702371597/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10834503173/10000000000) (13007583619/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (136024683/156250000) (3367894253/2000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2299086011/10000000000) (282376849/1000000000) hwi hi17 (by norm_num)
  have hZ := iadd (11004665723/10000000000) (3932647951/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5681671/500000000) (-48979859/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-2615360023/62500000) (-20431741601/500000000) hw hi17 (by norm_num)
  have hZI := isub (2042605993/50000000) (418408623821/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18119309357/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (2044125311/625000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (618346581/1250000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (19771836717/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18119309357/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (618346581/1250000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (69/128) (35/64) (56831/4096) (1821383/8388608) (18119309357/10000000000) (618346581/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (56831/4096) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56831/4096) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp177 rp178 h1 h2
  have hx2r : (19696123709174662317/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (19696123709174662317/2048000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3496017/1048576) (3500975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6833/2048) (2479/1048576) (by norm_num) hx2
  have hc2r : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961239081/2000000000) := cos_encl2 _ (6833/2048) (isub (-490768849/500000000) (-1961239081/2000000000) (imul_py (-4905399951/5000000000) (-9810772483/10000000000) pt157.1 hd2.1 (by norm_num)) (imul_nx (-2288539/5000000000) (2288539/5000000000) pt157.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956414263/5000000000) := sin_encl2 _ (6833/2048) (iadd (-979611257/5000000000) (-956414263/5000000000) (imul_py (-968014113/5000000000) (-968011407/5000000000) pt157.2 hd2.1 (by norm_num)) (imul_nx (-1449643/625000000) (1449643/625000000) pt157.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961239081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-956414263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6755120261/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6712351069/10000000000) := imul_px (-6755120261/10000000000) (-6712351069/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1348372429/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-654666569/5000000000) := imul_px (-1348372429/10000000000) (-654666569/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3244879739/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3287648931/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1348372429/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-654666569/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp179 rp180 h1 h2
  have hx3r : (31217617488622196459/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (31217617488622196459/2048000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1403257/524288) (1407111/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5489/2048) (1927/524288) (by norm_num) hx3
  have hc3r : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8937801537/10000000000) := cos_encl2 _ (5489/2048) (isub (-1121323699/1250000000) (-8937801537/10000000000) (imul_py (-4477112903/5000000000) (-8954165323/10000000000) pt158.1 hd3.1 (by norm_num)) (imul_px (-8181893/5000000000) (8181893/5000000000) pt158.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4485083437/10000000000) := sin_encl2 _ (5489/2048) (iadd (4419231549/10000000000) (4485083437/10000000000) (imul_nn (556517807/1250000000) (445217253/1000000000) pt158.2 hd3.1 (by norm_num)) (imul_nx (-32910907/10000000000) (32910907/10000000000) pt158.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8937801537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4485083437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-496161323/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4901228121/10000000000) := imul_px (-496161323/1000000000) (-4901228121/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1211688459/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2480689713/10000000000) := imul_nn (1211688459/5000000000) (2480689713/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1716733491/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-161357919/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1075004489/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (46854263/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp181 rp182 h1 h2
  have hx4r : (39392247418375751049/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (39392247418375751049/2048000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (100909/262144) (103379/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (399/1024) (1235/262144) (by norm_num) hx4
  have hc4r : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4634161279/5000000000) := cos_encl2 _ (399/1024) (isub (4616214019/5000000000) (4634161279/5000000000) (imul_nn (9250323969/10000000000) (9250426627/10000000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-17895931/10000000000) (17895931/10000000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3842212441/10000000000) := sin_encl2 _ (399/1024) (iadd (234688123/625000000) (3842212441/10000000000) (imul_nn (1899295063/5000000000) (3798632283/10000000000) pt159.2 hd4.1 (by norm_num)) (imul_px (-21790079/5000000000) (21790079/5000000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4634161279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3842212441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (432577791/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4389886643/10000000000) := imul_nn (432577791/1000000000) (4389886643/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1759378909/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (909920699/5000000000) := imul_nn (1759378909/10000000000) (909920699/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2609044419/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2776307453/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1417191699/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2991197973/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp183 rp184 h1 h2
  have hx5r : (91465966001489313777/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (91465966001489313777/4096000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3650093/1048576) (3661267/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1785/512) (5587/1048576) (by norm_num) hx5
  have hc5r : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393508769/10000000000) := cos_encl2 _ (1785/512) (isub (-4714827641/5000000000) (-9393508769/10000000000) (imul_py (-1176456103/1250000000) (-9411515227/10000000000) pt160.1 hd5.1 (by norm_num)) (imul_nx (-9003229/5000000000) (9003229/5000000000) pt160.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832320581/2500000000) := sin_encl2 _ (1785/512) (iadd (-1714812093/5000000000) (-832320581/2500000000) (imul_py (-3379477241/10000000000) (-3379429269/10000000000) pt160.2 hd5.1 (by norm_num)) (imul_nx (-10029389/2000000000) (10029389/2000000000) pt160.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9393508769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-832320581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3960111963/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-243477297/625000000) := imul_px (-3960111963/10000000000) (-243477297/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-720158657/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-138070607/1000000000) := imul_px (-720158657/5000000000) (-138070607/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-168883443/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1119329299/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (348516521/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1610491903/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp185 rp186 h1 h2
  have hx6r : (101827482395646513551/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (101827482395646513551/4096000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6302641/1048576) (6315087/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6161/1024) (6223/1048576) (by norm_num) hx6
  have hc6r : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9662399193/10000000000) := cos_encl2 _ (6161/1024) (isub (2407740197/2500000000) (9662399193/10000000000) (imul_nn (1205824381/1250000000) (9646764933/10000000000) pt161.1 hd6.1 (by norm_num)) (imul_nx (-781713/500000000) (781713/500000000) pt161.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1288538397/5000000000) := sin_encl2 _ (6161/1024) (iadd (-672906199/2500000000) (-1288538397/5000000000) (imul_py (-329296749/1250000000) (-1317163799/5000000000) pt161.2 hd6.1 (by norm_num)) (imul_px (-14312701/2500000000) (14312701/2500000000) pt161.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9662399193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1288538397/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3615080427/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3678010527/10000000000) := imul_nn (3615080427/10000000000) (3678010527/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-102457207/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-120916543/1250000000) := imul_px (-102457207/1000000000) (-120916543/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2264012883/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (639670307/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (184747007/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (643159559/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp187 rp188 h1 h2
  have hx7r : (110588019680909412949/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (110588019680909412949/4096000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (61145/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3835/2048) (215/32768) (by norm_num) hx7
  have hc7r : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1454660523/5000000000) := cos_encl2 _ (3835/2048) (isub (-3034681077/10000000000) (-1454660523/5000000000) (imul_py (-2972033049/10000000000) (-1485984537/5000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-15662007/2500000000) (15662007/2500000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (597977659/625000000) := sin_encl2 _ (3835/2048) (iadd (9528436339/10000000000) (597977659/625000000) (imul_nn (4773968339/5000000000) (1909628441/2000000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-19500339/10000000000) (19500339/10000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1454660523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (597977659/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-265761799/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-31367399/312500000) := imul_px (-265761799/2500000000) (-31367399/312500000) hp7 hc7 (by norm_num)
  have hi7 : (3287444843/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (670308037/2000000000) := imul_nn (3287444843/10000000000) (670308037/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1200965687/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (77746223/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3656938857/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (124834367/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp189 rp190 h1 h2
  have hx8r : (118176742255153622731/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (118176742255153622731/4096000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3899653/1048576) (3914491/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7631/2048) (7419/1048576) (by norm_num) hx8
  have hc8r : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300734551/10000000000) := cos_encl2 _ (7631/2048) (isub (-2094755441/2500000000) (-8300734551/10000000000) (imul_py (-8339982533/10000000000) (-4169886891/5000000000) pt163.1 hd8.1 (by norm_num)) (imul_nx (-39039231/10000000000) (39039231/10000000000) pt163.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5458524759/10000000000) := sin_encl2 _ (7631/2048) (iadd (-1394169697/2500000000) (-5458524759/10000000000) (imul_py (-1379417707/2500000000) (-5517532719/10000000000) pt163.2 hd8.1 (by norm_num)) (imul_nx (-1475199/250000000) (1475199/250000000) pt163.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300734551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5458524759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2731313671/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2662189461/10000000000) := imul_px (-2731313671/10000000000) (-2662189461/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1817832611/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-218830439/1250000000) := imul_px (-1817832611/10000000000) (-218830439/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-95646749/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1107265001/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (919553123/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (280507029/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp191 rp192 h1 h2
  have hx9r : (31217617488635381251/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (31217617488635381251/1024000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1403257/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5489/1024) (1927/262144) (by norm_num) hx9
  have hc9r : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (380890123/625000000) := cos_encl2 _ (5489/1024) (isub (597685887/1000000000) (380890123/625000000) (imul_nn (6035468883/10000000000) (1207126391/2000000000) pt164.1 hd9.1 (by norm_num)) (imul_nx (-58610013/10000000000) (58610013/10000000000) pt164.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7928568753/10000000000) := sin_encl2 _ (5489/1024) (iadd (-8017519089/10000000000) (-7928568753/10000000000) (imul_py (-7973151631/10000000000) (-7972936211/10000000000) pt164.2 hd9.1 (by norm_num)) (imul_px (-22183729/5000000000) (22183729/5000000000) pt164.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (380890123/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7928568753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (898651751/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (93216673/500000000) := imul_nn (898651751/5000000000) (93216673/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2452697019/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2384202923/10000000000) := imul_px (-2452697019/10000000000) (-2384202923/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (133477759/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (757068459/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-613590773/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-140146691/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp193 rp194 h1 h2
  have hx10r : (13085821341989143441/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (13085821341989143441/409600000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (34857/65536) (35863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1105/2048) (503/65536) (by norm_num) hx10
  have hc10r : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (269338337/312500000) := cos_encl2 _ (1105/2048) (isub (2134927901/2500000000) (269338337/312500000) (imul_nn (2144785711/2500000000) (1072424443/1250000000) pt165.1 hd10.1 (by norm_num)) (imul_px (-985781/250000000) (985781/250000000) pt165.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601677369/5000000000) := sin_encl2 _ (1105/2048) (iadd (126787669/250000000) (2601677369/5000000000) (imul_nn (321084693/625000000) (513750641/1000000000) pt165.2 hd10.1 (by norm_num)) (imul_px (-8231041/1250000000) (8231041/1250000000) pt165.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (269338337/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2601677369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2424197299/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2491069843/10000000000) := imul_nn (2424197299/10000000000) (2491069843/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (89979129/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1503907713/10000000000) := imul_nn (89979129/625000000) (1503907713/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2691152817/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1624069151/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (826075291/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (681880511/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp195 rp196 h1 h2
  have hx11r : (68137393124175485827/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (68137393124175485827/2048000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1944355/1048576) (1961181/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1907/1024) (8413/1048576) (by norm_num) hx11
  have hc11r : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2797032539/10000000000) := cos_encl2 _ (1907/1024) (isub (-2950820491/10000000000) (-2797032539/10000000000) (imul_py (-2873972767/10000000000) (-2873880263/10000000000) pt166.1 hd11.1 (by norm_num)) (imul_px (-19211931/2500000000) (19211931/2500000000) pt166.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9601173303/10000000000) := sin_encl2 _ (1907/1024) (iadd (9554747743/10000000000) (9601173303/10000000000) (imul_nn (478890319/500000000) (4789057333/5000000000) pt166.2 hd11.1 (by norm_num)) (imul_nx (-23058637/10000000000) (23058637/10000000000) pt166.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2797032539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9601173303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-50634591/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-376838807/5000000000) := imul_px (-50634591/625000000) (-376838807/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2574585523/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1318010321/5000000000) := imul_nn (2574585523/10000000000) (1318010321/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1880999361/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (155903793/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1700330407/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (124993177/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp197 rp198 h1 h2
  have hx12r : (141219729814048577353/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (141219729814048577353/4096000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802565/262144) (806907/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6287/2048) (2171/262144) (by norm_num) hx12
  have hc12r : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9967976907/10000000000) := cos_encl2 _ (6287/2048) (isub (-9980196063/10000000000) (-9967976907/10000000000) (imul_py (-9974257511/10000000000) (-9973915459/10000000000) pt167.1 hd12.1 (by norm_num)) (imul_px (-742319/1250000000) (742319/1250000000) pt167.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (99959037/1250000000) := sin_encl2 _ (6287/2048) (iadd (158609983/2500000000) (99959037/1250000000) (imul_nn (358521909/5000000000) (71706841/1000000000) pt167.2 hd12.1 (by norm_num)) (imul_nx (-41301943/5000000000) (41301943/5000000000) pt167.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9967976907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (99959037/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1307263633/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2561117397/10000000000) := imul_px (-1307263633/5000000000) (-2561117397/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (163009521/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (104745689/5000000000) := imul_nn (163009521/10000000000) (104745689/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-146705581/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-66656709/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (712734067/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2104636521/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp199 rp200 h1 h2
  have hx13r : (145768636933843301769/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (145768636933843301769/4096000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1093695/262144) (1098177/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4281/1024) (2241/262144) (by norm_num) hx13
  have hc13r : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15613559/31250000) := cos_encl2 _ (4281/1024) (isub (-5143893047/10000000000) (-15613559/31250000) (imul_py (-2535104299/5000000000) (-5070023329/10000000000) pt168.1 hd13.1 (by norm_num)) (imul_nx (-73684449/10000000000) (73684449/10000000000) pt168.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715135801/2000000000) := sin_encl2 _ (4281/1024) (iadd (-8662681717/10000000000) (-1715135801/2000000000) (imul_py (-8619337839/10000000000) (-8619022883/10000000000) pt168.2 hd13.1 (by norm_num)) (imul_nx (-21671939/5000000000) (21671939/5000000000) pt168.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-15613559/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1715135801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-258129169/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-307187723/2500000000) := imul_px (-258129169/2000000000) (-307187723/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2173539391/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2109018919/10000000000) := imul_px (-2173539391/10000000000) (-2109018919/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1619339/8000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1295407601/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (5430199/39062500) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2100254123/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp201 rp202 h1 h2
  have hx14r : (1874753338741392749/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (1874753338741392749/51200000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2726411/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2667/512) (4597/524288) (by norm_num) hx14
  have hc14r : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2420719631/5000000000) := cos_encl2 _ (2667/512) (isub (4687076467/10000000000) (2420719631/5000000000) (imul_nn (2382083147/5000000000) (952869887/2000000000) pt169.1 hd14.1 (by norm_num)) (imul_nx (-77089827/10000000000) (77089827/10000000000) pt169.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749985103/10000000000) := sin_encl2 _ (2667/512) (iadd (-8833871479/10000000000) (-8749985103/10000000000) (imul_py (-4396048637/5000000000) (-2197939827/2500000000) pt169.2 hd14.1 (by norm_num)) (imul_px (-8354841/2000000000) (8354841/2000000000) pt169.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2420719631/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749985103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1106911619/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1167186231/10000000000) := imul_nn (1106911619/10000000000) (1167186231/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-133105733/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1033209107/5000000000) := imul_px (-133105733/625000000) (-1033209107/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-917262131/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-12822137/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-46222549/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33835909/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp203 rp204 h1 h2
  have hx15r : (153901200978786332201/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (153901200978786332201/4096000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3228325/524288) (3237723/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12629/2048) (4699/524288) (by norm_num) hx15
  have hc15r : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9942438461/10000000000) := cos_encl2 _ (12629/2048) (isub (396846861/400000000) (9942438461/10000000000) (imul_nn (310362673/312500000) (198640089/200000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-10434011/10000000000) (10434011/10000000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-21502091/200000000) := sin_encl2 _ (12629/2048) (iadd (-626592549/5000000000) (-21502091/200000000) (imul_py (-291042051/2500000000) (-291030361/2500000000) pt170.2 hd15.1 (by norm_num)) (imul_px (-44508447/5000000000) (44508447/5000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9942438461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-21502091/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (28203163/125000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2309439247/10000000000) := imul_nn (28203163/125000000) (2309439247/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-5821821/200000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-61124533/2500000000) := imul_px (-5821821/200000000) (-61124533/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1338990909/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2181217877/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-515325917/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-210662223/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp205 rp206 h1 h2
  have hx16r : (78784494836777814851/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (78784494836777814851/2048000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (403415/524288) (413225/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1595/2048) (4905/524288) (by norm_num) hx16
  have hc16r : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (448951599/625000000) := cos_encl2 _ (1595/2048) (isub (3525740713/5000000000) (448951599/625000000) (imul_nn (3558598881/5000000000) (55605541/78125000) pt171.1 hd16.1 (by norm_num)) (imul_px (-4107271/625000000) (4107271/625000000) pt171.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3545453757/5000000000) := sin_encl2 _ (1595/2048) (iadd (1739355937/2500000000) (3545453757/5000000000) (imul_nn (7024011927/10000000000) (1404863867/2000000000) pt171.2 hd16.1 (by norm_num)) (imul_px (-66588179/10000000000) (66588179/10000000000) pt171.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (448951599/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3545453757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (193502661/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (201434499/1250000000) := imul_nn (193502661/1250000000) (201434499/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (763686339/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (159076547/1000000000) := imul_nn (763686339/5000000000) (159076547/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2887012197/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3792693869/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (124180211/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1380103247/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp207 rp208 h1 h2
  have hx17r : (40253586889001347589/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (40253586889001347589/1024000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (422321/262144) (427343/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3319/2048) (2511/262144) (by norm_num) hx17
  have hc17r : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80438879/2000000000) := cos_encl2 _ (3319/2048) (isub (-593553741/10000000000) (-80438879/2000000000) (imul_py (-497885489/10000000000) (-497862647/10000000000) pt172.1 hd17.1 (by norm_num)) (imul_px (-23917063/2500000000) (23917063/2500000000) pt172.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992366911/10000000000) := sin_encl2 _ (3319/2048) (iadd (9982370523/10000000000) (9992366911/10000000000) (imul_nn (4993569811/5000000000) (2496899453/2500000000) pt172.2 hd17.1 (by norm_num)) (imul_nx (-4769099/10000000000) (4769099/10000000000) pt172.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-80438879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992366911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-16109477/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-85414973/10000000000) := imul_px (-16109477/1250000000) (-85414973/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (529994903/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1084800197/5000000000) := imul_nn (529994903/2500000000) (1084800197/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2758136381/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (231704931/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (327087557/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3549703641/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp209 rp210 h1 h2
  have hx18r : (20532839671617934393/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4108518935262775937/102400000000000000) := imul_nn (20532839671617934393/512000000000000000) (4108518935262775937/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2520773/1048576) (2540859/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4943/2048) (10043/1048576) (by norm_num) hx18
  have hc18r : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1480174377/2000000000) := cos_encl2 _ (4943/2048) (isub (-1505734681/2000000000) (-1480174377/2000000000) (imul_py (-3732471921/5000000000) (-933075181/1250000000) pt173.1 hd18.1 (by norm_num)) (imul_px (-63729563/10000000000) (63729563/10000000000) pt173.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3362707263/5000000000) := sin_encl2 _ (4943/2048) (iadd (3291057291/5000000000) (3362707263/5000000000) (imul_nn (6653611957/10000000000) (6653917151/10000000000) pt173.2 hd18.1 (by norm_num)) (imul_nx (-571979/80000000) (571979/80000000) pt173.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1480174377/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3362707263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-792534911/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-761685131/5000000000) := imul_px (-792534911/5000000000) (-761685131/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1354840047/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1415953519/10000000000) := imul_nn (1354840047/10000000000) (1415953519/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1173066559/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1091954317/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3971540503/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (124141429/250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-503322693/5000000000) (-66443223/1250000000) hM hS18 (by norm_num)
  have e2 := imul_nn (3444009679/625000000) (3446500669/500000000) hT hI18 (by norm_num)
  have e3 := icmul (-7132814199/2500000000) (-6855166179/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (12783126341/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (64027817/15625000) := iadd (12783126341/5000000000) (64027817/15625000) (iadd (27048754739/5000000000) (17099616899/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1017250757/625000000) (30315594999/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1144428799/5000000000) (-179960429/1000000000) hM hI18 (by norm_num)
  have f3 := icmul (12193560423/5000000000) (12743581671/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-370577347/500000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (8217331751/10000000000) := isub (-370577347/500000000) (8217331751/10000000000) (isub (9037808201/5000000000) (32604452597/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (690277149/10000000000) (365309061/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (3671499/1953125) (19655343063/10000000000) hT hi18 (by norm_num)
  have hY := iadd (19488352029/10000000000) (4077192237/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22002905259/10000000000) (-5284097617/2500000000) hT hr18 (by norm_num)
  have v2 := imul_py (-163166519/2500000000) (-76738987/1250000000) hM hi18 (by norm_num)
  have hYI := isub (-21388993363/10000000000) (-2560465549/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1929438879491/10000000000) (-77101245141/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (2167930603/2000000000) (3253440857/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (293634360027/10000000000) (19114345883/625000000) hw hr18 (by norm_num)
  have g2 := imul_nn (3671499/25000000) (1842688413/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (295102959627/10000000000) (307672222541/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2062772369/10000000000) (-330256101/2000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-34149947139/1250000000) (-65287409119/2500000000) hw hi18 (by norm_num)
  have hZI := isub (259086864107/10000000000) (271548296607/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8369744747/5000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (4082254413/1250000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2014895739/5000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (20168996473/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8369744747/5000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2014895739/5000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (69/128) (35/64) (28429/2048) (3532237/16777216) (8369744747/5000000000) (2014895739/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt211.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt211.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt211.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt211.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-678594273/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6742782849/10000000000) := imul_px (-678594273/1000000000) (-6742782849/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1385622647/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-168249133/1250000000) := imul_px (-1385622647/10000000000) (-168249133/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (321405727/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3257217151/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1385622647/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-168249133/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp110 rp111 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt212.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt212.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt212.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt212.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5022250641/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2480782703/5000000000) := imul_px (-5022250641/10000000000) (-2480782703/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (240797017/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (493075367/2000000000) := imul_nn (240797017/1000000000) (493075367/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1808193371/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-340869651/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1022347523/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1119383771/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt213.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt213.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt213.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt213.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4356586537/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1105462249/2500000000) := imul_nn (4356586537/10000000000) (1105462249/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1816737821/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (939377389/5000000000) := imul_nn (1816737821/10000000000) (939377389/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1274196583/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2717500741/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (88721417/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2998138549/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt214.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt214.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt214.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt214.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-499372023/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-785806343/2000000000) := imul_px (-499372023/1250000000) (-785806343/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-750951517/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1440107827/10000000000) := imul_px (-750951517/5000000000) (-1440107827/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-723291509/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-605765487/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (133718231/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (779015361/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp119 rp120 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt215.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt215.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt215.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt215.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3677755739/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (149651947/400000000) := imul_nn (3677755739/10000000000) (149651947/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-995526531/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-937653351/10000000000) := imul_px (-995526531/10000000000) (-937653351/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2231172721/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2529767701/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (341655779/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (620377371/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt216.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt216.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt216.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt216.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1124154451/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1062991729/10000000000) := imul_px (-1124154451/10000000000) (-1062991729/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3323421171/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3389021453/10000000000) := imul_nn (3323421171/10000000000) (3389021453/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (110701827/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (366693993/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (73301539/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (501174853/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp125 rp126 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt217.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt217.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt217.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt217.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1375498909/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-268075267/1000000000) := imul_px (-1375498909/5000000000) (-268075267/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1884935311/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-908292763/5000000000) := imul_px (-1884935311/10000000000) (-908292763/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-410994887/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-606988349/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1780141639/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1096406649/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp128 rp129 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt218.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt218.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt218.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt218.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (93213031/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (483110777/2500000000) := imul_nn (93213031/500000000) (483110777/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-493512391/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1199000151/5000000000) := imul_px (-493512391/2000000000) (-1199000151/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (13767567/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71846641/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-171855079/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-51296751/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp131 rp132 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt219.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt219.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt219.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt219.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2445218679/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (100533703/400000000) := imul_nn (2445218679/10000000000) (100533703/400000000) hp10 hc10 (by norm_num)
  have hi10 : (93964749/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1568966309/10000000000) := imul_nn (93964749/625000000) (1568966309/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2665499751/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (646361797/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (204003917/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (272755861/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp134 rp135 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt220.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt220.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt220.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt220.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-867009031/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-809145989/10000000000) := imul_px (-867009031/10000000000) (-809145989/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1305167103/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (668318533/2500000000) := imul_nn (1305167103/5000000000) (668318533/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (11240567/62500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (605665749/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1713174937/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4037053437/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp137 rp138 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt221.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt221.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt221.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt221.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2668178299/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-653585939/2500000000) := imul_px (-2668178299/10000000000) (-653585939/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (123811069/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (42730153/2500000000) := imul_nn (123811069/10000000000) (42730153/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-869687579/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-4792019/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3550160943/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4207974049/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp140 rp141 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt222.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt222.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt222.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt222.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1280428469/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-152135937/1250000000) := imul_px (-1280428469/10000000000) (-152135937/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-559655639/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1086337603/5000000000) := imul_px (-559655639/2500000000) (-1086337603/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-134382253/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5503001/39062500) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1311538387/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2035298843/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp143 rp144 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt223.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt223.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt223.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt223.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1167118027/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (614640617/5000000000) := imul_nn (1167118027/10000000000) (614640617/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-430701539/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1044280721/5000000000) := imul_px (-430701539/2000000000) (-1044280721/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-982998021/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-89743511/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-210492327/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-53262599/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp146 rp147 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt224.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt224.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt224.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt224.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2309340941/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1181539039/5000000000) := imul_nn (2309340941/10000000000) (1181539039/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-255100987/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-207615163/10000000000) := imul_px (-255100987/10000000000) (-207615163/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (33158573/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (136474441/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-219414059/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-130438881/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp149 rp150 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt225.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt225.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt225.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt225.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1552366371/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (323329747/2000000000) := imul_nn (1552366371/10000000000) (323329747/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (795337179/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1655082601/10000000000) := imul_nn (795337179/5000000000) (1655082601/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2878709291/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3800239791/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (493604063/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1394204839/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp152 rp153 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt226.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt226.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt226.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt226.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-172584917/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-25565239/2000000000) := imul_px (-172584917/10000000000) (-25565239/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1082341651/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1108051099/5000000000) := imul_nn (1082341651/5000000000) (1108051099/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1353062187/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (918103399/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (531657473/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3610307037/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp155 rp156 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1644187974479742581/40960000000000000) := imul_nn (10271297338150415387/256000000000000000) (1644187974479742581/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540731/1048576) (2560837/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2491/1024) (10053/1048576) (by norm_num) hx18
  have hc18r : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3763762771/5000000000) := cos_encl2 _ (2491/1024) (isub (-1530542339/2000000000) (-3763762771/5000000000) (imul_py (-7590293037/10000000000) (-37949721/50000000) pt227.1 hd18.1 (by norm_num)) (imul_px (-31209329/5000000000) (31209329/5000000000) pt227.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583334941/10000000000) := sin_encl2 _ (2491/1024) (iadd (6437495077/10000000000) (6583334941/10000000000) (imul_nn (3255132701/5000000000) (813820577/1250000000) pt227.2 hd18.1 (by norm_num)) (imul_nx (-2910813/400000000) (2910813/400000000) pt227.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3763762771/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583334941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-164798069/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1584825909/10000000000) := imul_px (-164798069/1000000000) (-1584825909/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (338833423/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1417694707/10000000000) := imul_nn (338833423/2500000000) (1417694707/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (264535921/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2087587687/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4013621057/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (314250109/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp175 rp176 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4187360283248347709/102400000000000000) := imul_nn (83707455738695971071/2048000000000000000) (4187360283248347709/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3327829/1048576) (3348651/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (815/256) (10411/1048576) (by norm_num) hx19
  have hc19r : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997303887/2000000000) := cos_encl2 _ (815/256) (isub (-624709361/625000000) (-1997303887/2000000000) (imul_py (-9991180837/10000000000) (-4995344187/5000000000) pt228.1 hd19.1 (by norm_num)) (imul_nx (-4168939/10000000000) (4168939/10000000000) pt228.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-320667317/10000000000) := sin_encl2 _ (815/256) (iadd (-519086957/10000000000) (-320667317/10000000000) (imul_py (-209943743/5000000000) (-104966697/2500000000) pt228.2 hd19.1 (by norm_num)) (imul_nx (-99199471/10000000000) (99199471/10000000000) pt228.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1997303887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-320667317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-261439047/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2042141037/10000000000) := imul_px (-261439047/1250000000) (-2042141037/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-10861819/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-13114637/2000000000) := imul_px (-10861819/1000000000) (-13114637/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-258342173/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (908933/200000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3905002867/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4962428559/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-10651559/5000000000) (19375663/400000000) hM hS19 (by norm_num)
  have e2 := imul_nn (10841340479/2000000000) (8614738421/1250000000) hT hI19 (by norm_num)
  have e3 := icmul (-4967341893/1250000000) (-38800679703/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (14446664133/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (765040481/250000000) := iadd (14446664133/10000000000) (765040481/250000000) (iadd (54185399277/10000000000) (69402298943/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3587840457/2500000000) (157790081/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-581534597/2500000000) (-1799962259/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-206374561/1000000000) (-249178103/2000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-5652754527/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2510522161/5000000000) := isub (-5652754527/5000000000) (2510522161/5000000000) (isub (-12551399569/10000000000) (369662339/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (117662423/1250000000) (980396427/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1508482847/10000000000) (-910244177/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-567183463/10000000000) (280609/40000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7261699311/2500000000) (-28347669697/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (30225139/10000000000) (50914777/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-29097712021/10000000000) (-7094473709/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-965637739003/5000000000) (-482341714501/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1735168457/2000000000) (5424976349/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (78800784723/2000000000) (100982164093/2500000000) hw hr19 (by norm_num)
  have g2 := imul_px (-117850223/10000000000) (-56890261/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (24617879587/625000000) (403871766111/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-453856207/2000000000) (-442932339/2500000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (12651472991/10000000000) (10488582341/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-23246445717/10000000000) (-14423202347/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3227831701/2000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (510259037/156250000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (695370067/2500000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (9753320337/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3227831701/2000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (695370067/2500000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (17/32) (69/128) (56885/4096) (219413/1048576) (3227831701/2000000000) (695370067/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (56885/4096) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56885/4096) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (3942967736609951139/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (3942967736609951139/409600000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3505599/1048576) (3510849/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1713/512) (2625/1048576) (by norm_num) hx2
  have hc2r : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9787311787/10000000000) := cos_encl2 _ (1713/512) (isub (-9797491047/10000000000) (-9787311787/10000000000) (imul_py (-244810419/250000000) (-4896193037/5000000000) pt229.1 hd2.1 (by norm_num)) (imul_nx (-5074287/10000000000) (5074287/10000000000) pt229.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2002441127/10000000000) := sin_encl2 _ (1713/512) (iadd (-256434507/1250000000) (-2002441127/10000000000) (imul_py (-253370221/1250000000) (-405391083/2000000000) pt229.2 hd2.1 (by norm_num)) (imul_nx (-1532143/625000000) (1532143/625000000) pt229.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9787311787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2002441127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1355884759/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6735802369/10000000000) := imul_px (-1355884759/2000000000) (-6735802369/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1419529299/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-86132229/625000000) := imul_px (-1419529299/10000000000) (-86132229/625000000) hp2 hs2 (by norm_num)
  have hS2 : (644115241/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3264197631/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1419529299/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-86132229/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp110 rp111 h1 h2
  have hx3r : (6249456004083242053/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (6249456004083242053/409600000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2821811/1048576) (2829645/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5519/2048) (3917/1048576) (by norm_num) hx3
  have hc3r : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9002277713/10000000000) := cos_encl2 _ (5519/2048) (isub (-2258654929/2500000000) (-9002277713/10000000000) (imul_py (-9018480177/10000000000) (-2254604313/2500000000) pt230.1 hd3.1 (by norm_num)) (imul_px (-16139539/10000000000) (16139539/10000000000) pt230.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4354223061/10000000000) := sin_encl2 _ (5519/2048) (iadd (857363017/2000000000) (4354223061/10000000000) (imul_nn (540063/1250000) (2160267073/5000000000) pt230.2 hd3.1 (by norm_num)) (imul_nx (-6737783/2000000000) (6737783/2000000000) pt230.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9002277713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4354223061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5040102111/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-199165487/400000000) := imul_px (-5040102111/10000000000) (-199165487/400000000) hp3 hc3 (by norm_num)
  have hi3 : (296378331/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (303633821/1250000000) := imul_nn (296378331/1250000000) (303633821/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-909762953/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-214367443/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (951497349/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (131369363/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (7885935473225192583/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (7885935473225192583/409600000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (211325/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (835/2048) (2435/524288) (by norm_num) hx4
  have hc4r : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367948349/400000000) := cos_encl2 _ (835/2048) (isub (1145222313/1250000000) (367948349/400000000) (imul_nn (2295048527/2500000000) (9180293121/10000000000) pt231.1 hd4.1 (by norm_num)) (imul_px (-4603901/2500000000) (4603901/2500000000) pt231.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (801552429/2000000000) := sin_encl2 _ (835/2048) (iadd (3922445583/10000000000) (801552429/2000000000) (imul_nn (3965082481/10000000000) (3965125247/10000000000) pt231.2 hd4.1 (by norm_num)) (imul_px (-21318449/5000000000) (21318449/5000000000) pt231.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (367948349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (801552429/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (867883989/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (176174327/400000000) := imul_nn (867883989/2000000000) (176174327/400000000) hp4 hc4 (by norm_num)
  have hi4 : (371568437/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1918923677/10000000000) := imul_nn (371568437/2000000000) (1918923677/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2519894039/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2689418631/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1404669767/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2969878581/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5r : (18310575129752140959/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (18310575129752140959/819200000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3671919/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7183/2048) (5777/1048576) (by norm_num) hx5
  have hc5r : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318778741/10000000000) := cos_encl2 _ (7183/2048) (isub (-9358327121/10000000000) (-9318778741/10000000000) (imul_py (-2334655949/2500000000) (-4669241033/5000000000) pt232.1 hd5.1 (by norm_num)) (imul_nx (-788133/400000000) (788133/400000000) pt232.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11015067/31250000) := sin_encl2 _ (7183/2048) (iadd (-906943927/2500000000) (-11015067/31250000) (imul_py (-3576325713/10000000000) (-715254287/2000000000) pt232.2 hd5.1 (by norm_num)) (imul_nx (-10289999/2000000000) (10289999/2000000000) pt232.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318778741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-11015067/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3979885139/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1956772537/5000000000) := imul_px (-3979885139/10000000000) (-1956772537/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-308562213/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-370073911/2500000000) := imul_px (-308562213/2000000000) (-370073911/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-14599911/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1224126443/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1266528469/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1489582937/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp119 rp120 h1 h2
  have hx6r : (20384847481396955617/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (20384847481396955617/819200000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3163539/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6185/1024) (3181/524288) (by norm_num) hx6
  have hc6r : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860230201/5000000000) := cos_encl2 _ (6185/1024) (isub (9691066909/10000000000) (4860230201/5000000000) (imul_nn (2426418583/2500000000) (9705852979/10000000000) pt233.1 hd6.1 (by norm_num)) (imul_nx (-14607423/10000000000) (14607423/10000000000) pt233.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469728543/2000000000) := sin_encl2 _ (6185/1024) (iadd (-308307901/1250000000) (-469728543/2000000000) (imul_py (-2407575119/10000000000) (-601882701/2500000000) pt233.2 hd6.1 (by norm_num)) (imul_px (-58888089/10000000000) (58888089/10000000000) pt233.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860230201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469728543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1844460029/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1876135367/5000000000) := imul_nn (1844460029/5000000000) (1876135367/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-9520987/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-894014591/10000000000) := imul_px (-9520987/100000000) (-894014591/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1114464479/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2528144291/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (314429769/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (297784173/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7r : (22138619765791669883/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (22138619765791669883/819200000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1983841/1048576) (1997471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (243/128) (6815/1048576) (by norm_num) hx7
  have hc7r : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578251137/5000000000) := cos_encl2 _ (243/128) (isub (-3279641337/10000000000) (-1578251137/5000000000) (imul_py (-321810579/1000000000) (-3218037821/10000000000) pt234.1 hd7.1 (by norm_num)) (imul_px (-61535547/10000000000) (61535547/10000000000) pt234.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (296529879/312500000) := sin_encl2 _ (243/128) (iadd (2361731337/2500000000) (296529879/312500000) (imul_nn (9467840753/10000000000) (9468040723/10000000000) pt234.2 hd7.1 (by norm_num)) (imul_nx (-4183081/2000000000) (4183081/2000000000) pt234.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1578251137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (296529879/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-18225867/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-276430039/2500000000) := imul_px (-18225867/156250000) (-276430039/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1654625099/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3374894939/10000000000) := imul_nn (1654625099/5000000000) (3374894939/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (106247347/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (284484827/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3623679967/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (794092657/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp125 rp126 h1 h2
  have hx8r : (23657806419680856677/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (23657806419680856677/819200000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (245525/65536) (246443/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (7687/2048) (459/65536) (by norm_num) hx8
  have hc8r : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8145581999/10000000000) := cos_encl2 _ (7687/2048) (isub (-8226237013/10000000000) (-8145581999/10000000000) (imul_py (-4093004947/5000000000) (-4092904559/5000000000) pt235.1 hd8.1 (by norm_num)) (imul_nx (-40227119/10000000000) (40227119/10000000000) pt235.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5686152289/10000000000) := sin_encl2 _ (7687/2048) (iadd (-725119907/1250000000) (-5686152289/10000000000) (imul_py (-5743626209/10000000000) (-717935667/1250000000) pt235.2 hd8.1 (by norm_num)) (imul_nx (-57333047/10000000000) (57333047/10000000000) pt235.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8145581999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5686152289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2725428979/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-663804193/2500000000) := imul_px (-2725428979/10000000000) (-663804193/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-960955929/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-463379011/2500000000) := imul_px (-960955929/5000000000) (-463379011/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1662955509/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1232792637/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1701768109/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2116947241/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp128 rp129 h1 h2
  have hx9r : (6249456004085881517/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (6249456004085881517/204800000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2821811/524288) (2829645/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5519/1024) (3917/524288) (by norm_num) hx9
  have hc9r : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6324818583/10000000000) := cos_encl2 _ (5519/1024) (isub (3104100203/5000000000) (6324818583/10000000000) (imul_nn (195825689/312500000) (6266596941/10000000000) pt236.1 hd9.1 (by norm_num)) (imul_nx (-29110821/5000000000) (29110821/5000000000) pt236.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3872947271/5000000000) := sin_encl2 _ (5519/1024) (iadd (-1567949717/2000000000) (-3872947271/5000000000) (imul_py (-7792930309/10000000000) (-3896356409/5000000000) pt236.2 hd9.1 (by norm_num)) (imul_px (-11704569/2500000000) (11704569/2500000000) pt236.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6324818583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3872947271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (118699591/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1968370771/10000000000) := imul_nn (118699591/625000000) (1968370771/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2439837881/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2369600087/10000000000) := imul_px (-2439837881/10000000000) (-2369600087/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (236237947/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (367789067/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-184517443/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-126326423/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp131 rp132 h1 h2
  have hx10r : (2619651060298261247/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (2619651060298261247/81920000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (294769/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1167/2048) (3983/524288) (by norm_num) hx10
  have hc10r : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4230471317/5000000000) := cos_encl2 _ (1167/2048) (isub (4189365389/5000000000) (4230471317/5000000000) (imul_nn (4209857609/5000000000) (4209979097/5000000000) pt237.1 hd10.1 (by norm_num)) (imul_px (-1024611/250000000) (1024611/250000000) pt237.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5458806667/10000000000) := sin_encl2 _ (1167/2048) (iadd (5330718653/10000000000) (5458806667/10000000000) (imul_nn (269734241/500000000) (10789681/20000000) pt237.2 hd10.1 (by norm_num)) (imul_px (-63966167/10000000000) (63966167/10000000000) pt237.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4230471317/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5458806667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2421673223/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2489825619/10000000000) := imul_nn (2421673223/10000000000) (2489825619/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1540717677/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (803189271/5000000000) := imul_nn (1540717677/10000000000) (803189271/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (265791117/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3225403753/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (160529581/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (5287991/39062500) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp134 rp135 h1 h2
  have hx11r : (13640427259308203309/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (13640427259308203309/409600000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1977503/1048576) (1994593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3879/2048) (8545/1048576) (by norm_num) hx11
  have hc11r : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549545409/5000000000) := cos_encl2 _ (3879/2048) (isub (-1626869103/5000000000) (-1549545409/5000000000) (imul_py (-3176467249/10000000000) (-127054471/400000000) pt238.1 hd11.1 (by norm_num)) (imul_px (-77270957/10000000000) (77270957/10000000000) pt238.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (475398841/500000000) := sin_encl2 _ (3879/2048) (iadd (4727945487/5000000000) (475398841/500000000) (imul_nn (9481776473/10000000000) (9482091321/10000000000) pt238.2 hd11.1 (by norm_num)) (imul_nx (-25885499/10000000000) (25885499/10000000000) pt238.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1549545409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (475398841/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-455106433/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-170172087/2000000000) := imul_px (-455106433/5000000000) (-170172087/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (64903257/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2659796911/10000000000) := imul_nn (64903257/250000000) (2659796911/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (13653893/78125000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1187271659/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (679755637/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4013522607/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp137 rp138 h1 h2
  have hx12r : (28270782954627415751/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (28270782954627415751/819200000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3244611/1048576) (3261885/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3177/1024) (8637/1048576) (by norm_num) hx12
  have hc12r : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988820099/10000000000) := cos_encl2 _ (3177/1024) (isub (-9995591037/10000000000) (-9988820099/10000000000) (imul_py (-1998475011/2000000000) (-9992036081/10000000000) pt239.1 hd12.1 (by norm_num)) (imul_px (-1607991/5000000000) (1607991/5000000000) pt239.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472742691/10000000000) := sin_encl2 _ (3177/1024) (iadd (61623471/2000000000) (472742691/10000000000) (imul_nn (1952117/50000000) (195218323/5000000000) pt239.2 hd12.1 (by norm_num)) (imul_nx (-16461209/2000000000) (16461209/2000000000) pt239.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9988820099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (472742691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2669891839/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-130839177/500000000) := imul_px (-2669891839/10000000000) (-130839177/500000000) hp12 hc12 (by norm_num)
  have hi12 : (20179471/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (126272859/10000000000) := imul_nn (20179471/2500000000) (126272859/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-184438707/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-121120111/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3479496069/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2069897733/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp140 rp141 h1 h2
  have hx13r : (29181428839829234823/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (29181428839829234823/819200000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4410165/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8631/2048) (8907/1048576) (by norm_num) hx13
  have hc13r : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-940438223/2000000000) := cos_encl2 _ (8631/2048) (isub (-4851613681/10000000000) (-940438223/2000000000) (imul_py (-4776988569/10000000000) (-4776816227/10000000000) pt240.1 hd13.1 (by norm_num)) (imul_nx (-9328139/1250000000) (9328139/1250000000) pt240.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8744342001/10000000000) := sin_encl2 _ (8631/2048) (iadd (-1765162807/2000000000) (-8744342001/10000000000) (imul_py (-2196309123/2500000000) (-1098114943/1250000000) pt240.2 hd13.1 (by norm_num)) (imul_nx (-40577543/10000000000) (40577543/10000000000) pt240.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-940438223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8744342001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-155243747/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1179817729/10000000000) := imul_px (-155243747/1250000000) (-1179817729/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2259293557/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1097013017/5000000000) := imul_px (-2259293557/10000000000) (-1097013017/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2164143511/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1422057951/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (76262657/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (243221179/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp143 rp144 h1 h2
  have hx14r : (375306940487776483/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (375306940487776483/10240000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5489043/1048576) (5507693/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10739/2048) (9325/1048576) (by norm_num) hx14
  have hc14r : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142902451/10000000000) := cos_encl2 _ (10739/2048) (isub (2494678371/5000000000) (5142902451/10000000000) (imul_nn (5066029429/10000000000) (1266557441/2500000000) pt241.1 hd14.1 (by norm_num)) (imul_nx (-76672687/10000000000) (76672687/10000000000) pt241.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2144070531/2500000000) := sin_encl2 _ (10739/2048) (iadd (-8666731147/10000000000) (-2144070531/2500000000) (imul_py (-8621677099/10000000000) (-2155334043/2500000000) pt241.2 hd14.1 (by norm_num)) (imul_px (-1407939/312500000) (1407939/312500000) pt241.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5142902451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2144070531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1202845057/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1265691941/10000000000) := imul_nn (1202845057/10000000000) (1265691941/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1066461193/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2067588889/10000000000) := imul_px (-1066461193/5000000000) (-2067588889/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-480649227/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-15636601/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-456359937/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-121819457/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp146 rp147 h1 h2
  have hx15r : (30809487137929160167/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (30809487137929160167/819200000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3246983/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6351/1024) (4729/524288) (by norm_num) hx15
  have hc15r : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987242251/5000000000) := cos_encl2 _ (6351/1024) (isub (9959476231/10000000000) (4987242251/5000000000) (imul_nn (9966777639/10000000000) (4983591547/5000000000) pt242.1 hd15.1 (by norm_num)) (imul_nx (-228169/312500000) (228169/312500000) pt242.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719546599/10000000000) := sin_encl2 _ (6351/1024) (iadd (-899384557/10000000000) (-719546599/10000000000) (imul_py (-809482043/10000000000) (-809449113/10000000000) pt242.2 hd15.1 (by norm_num)) (imul_px (-44951257/5000000000) (44951257/5000000000) pt242.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4987242251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-719546599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2313393827/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2366422373/10000000000) := imul_nn (2313393827/10000000000) (2366422373/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-13336051/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-167136767/10000000000) := imul_px (-13336051/625000000) (-167136767/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1352095373/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2210056363/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-112609669/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-4514941/156250000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp149 rp150 h1 h2
  have hx16r : (15771870946455652717/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (15771870946455652717/409600000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (845301/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (835/1024) (9739/1048576) (by norm_num) hx16
  have hc16r : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6923173669/10000000000) := cos_encl2 _ (835/1024) (isub (1696910837/2500000000) (6923173669/10000000000) (imul_nn (6855260661/10000000000) (1713889089/2500000000) pt243.1 hd16.1 (by norm_num)) (imul_px (-67617313/10000000000) (67617313/10000000000) pt243.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835968919/2500000000) := sin_encl2 _ (835/1024) (iadd (7216215123/10000000000) (1835968919/2500000000) (imul_nn (3639944197/5000000000) (1456040481/2000000000) pt243.2 hd16.1 (by norm_num)) (imul_px (-63673271/10000000000) (63673271/10000000000) pt243.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6923173669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1835968919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (23792649/156250000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (3174291/20000000) := imul_nn (23792649/156250000) (3174291/20000000) hp16 hc16 (by norm_num)
  have hi16 : (1618874673/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (841795959/5000000000) := imul_nn (1618874673/10000000000) (841795959/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2874824909/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3797201863/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (492777983/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (697317847/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp152 rp153 h1 h2
  have hx17r : (8058367053829218763/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (8058367053829218763/204800000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1728433/1048576) (1748047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3395/2048) (9807/1048576) (by norm_num) hx17
  have hc17r : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774879417/10000000000) := cos_encl2 _ (3395/2048) (isub (-240316233/2500000000) (-774879417/10000000000) (imul_py (-868091159/10000000000) (-86805319/1000000000) pt244.1 hd17.1 (by norm_num)) (imul_px (-93173773/10000000000) (93173773/10000000000) pt244.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246296077/1250000000) := sin_encl2 _ (3395/2048) (iadd (1244211867/1250000000) (1246296077/1250000000) (imul_nn (9961813919/10000000000) (9962249633/10000000000) pt244.2 hd17.1 (by norm_num)) (imul_nx (-8118983/10000000000) (8118983/10000000000) pt244.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-774879417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1246296077/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-213386723/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-168246061/10000000000) := imul_px (-213386723/10000000000) (-168246061/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (432240149/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2213275669/10000000000) := imul_nn (432240149/2000000000) (2213275669/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1330719093/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1814477901/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (331747341/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3607911363/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp155 rp156 h1 h2
  have hx18r : (4110469936196745431/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (4110469936196745431/102400000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2560689/1048576) (2580815/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5021/2048) (10063/1048576) (by norm_num) hx18
  have hc18r : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-306058091/400000000) := cos_encl2 _ (5021/2048) (isub (-7773972173/10000000000) (-306058091/400000000) (imul_py (-1928222453/2500000000) (-1928133659/2500000000) pt245.1 hd18.1 (by norm_num)) (imul_px (-61082361/10000000000) (61082361/10000000000) pt245.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438870449/10000000000) := sin_encl2 _ (5021/2048) (iadd (1258107769/2000000000) (6438870449/10000000000) (imul_nn (6364558097/10000000000) (6364851197/10000000000) pt245.2 hd18.1 (by norm_num)) (imul_nx (-18504813/2500000000) (18504813/2500000000) pt245.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-306058091/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6438870449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1674093647/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-12887337/80000000) := imul_px (-1674093647/10000000000) (-12887337/80000000) hp18 hc18 (by norm_num)
  have hi18 : (82774619/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1386584859/10000000000) := imul_nn (82774619/625000000) (1386584859/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (987344539/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2018038677/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (497296579/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2497248111/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp175 rp176 h1 h2
  have hx19r : (33498882265965882123/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (33498882265965882123/819200000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1673935/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6559/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4987437071/5000000000) := cos_encl2 _ (6559/2048) (isub (-4993694273/5000000000) (-4987437071/5000000000) (imul_py (-1247671737/1250000000) (-1247611099/1250000000) pt246.1 hd19.1 (by norm_num)) (imul_nx (-120293/200000000) (120293/200000000) pt246.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102324947/2000000000) := sin_encl2 _ (6559/2048) (iadd (-44279301/625000000) (-102324947/2000000000) (imul_py (-610061601/10000000000) (-12200639/200000000) pt246.2 hd19.1 (by norm_num)) (imul_nx (-19681443/2000000000) (19681443/2000000000) pt246.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4987437071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-102324947/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-4179693/20000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1019879847/5000000000) := imul_px (-4179693/20000000) (-1019879847/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-37061517/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-104622023/10000000000) := imul_px (-37061517/2500000000) (-104622023/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1102501961/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-21721017/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (957531641/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4889874199/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp248 rp249 h1 h2
  have hx20r : (34082446076213038473/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (10655819697034733059/256000000000000000) := imul_nn (34082446076213038473/819200000000000000) (10655819697034733059/256000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2047571/524288) (2058157/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8019/2048) (5293/524288) (by norm_num) hx20
  have hc20r : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7080732341/10000000000) := cos_encl2 _ (8019/2048) (isub (-1444444813/2000000000) (-7080732341/10000000000) (imul_py (-715166043/1000000000) (-893911997/1250000000) pt247.1 hd20.1 (by norm_num)) (imul_nx (-14112727/2000000000) (14112727/2000000000) pt247.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3458494759/5000000000) := sin_encl2 _ (8019/2048) (iadd (-882718283/1250000000) (-3458494759/5000000000) (imul_py (-6989545987/10000000000) (-1397837959/2000000000) pt247.2 hd20.1 (by norm_num)) (imul_nx (-72200277/10000000000) (72200277/10000000000) pt247.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7080732341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3458494759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1470615213/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1408449979/10000000000) := imul_px (-1470615213/10000000000) (-1408449979/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1437938147/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1375879397/10000000000) := imul_px (-1437938147/10000000000) (-1375879397/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1286558587/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-357542749/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2392188417/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1756997401/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp251 rp252 h1 h2
  have hx21r : (34637531773968666337/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (67683539443658789/1600000000000000) := imul_nn (34637531773968666337/819200000000000000) (67683539443658789/1600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1201413/262144) (1206779/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9407/2048) (2683/262144) (by norm_num) hx21
  have hc21r : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086771791/10000000000) := cos_encl2 _ (9407/2048) (isub (-258015991/2000000000) (-1086771791/10000000000) (imul_py (-1188456997/10000000000) (-1188394749/10000000000) pt250.1 hd21.1 (by norm_num)) (imul_nx (-50811479/5000000000) (50811479/5000000000) pt250.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1983288729/2000000000) := sin_encl2 _ (9407/2048) (iadd (-9941291011/10000000000) (-1983288729/2000000000) (imul_py (-1241140919/1250000000) (-1241075913/1250000000) pt250.2 hd21.1 (by norm_num)) (imul_nx (-12163659/10000000000) (12163659/10000000000) pt250.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1086771791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1983288729/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-51193869/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-105280803/5000000000) := imul_px (-51193869/2000000000) (-105280803/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-39449737/200000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-384261411/2000000000) := imul_px (-39449737/200000000) (-384261411/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2829086519/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-820366301/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (419701567/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1592687747/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (756275183/10000000000) (663067153/5000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (116575799/200000000) (22129649673/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-1075071249/2000000000) (-2210896863/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (151213611/1250000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (19033990253/10000000000) := iadd (151213611/1250000000) (19033990253/10000000000) (iadd (6585065133/10000000000) (23455783979/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4913603881/1250000000) (-4557279007/2000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-373286191/5000000000) (-193456191/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-828444477/200000000) (-8069489631/2000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (616036649/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (19382401197/10000000000) := isub (616036649/5000000000) (19382401197/10000000000) (isub (-39115374857/10000000000) (-22039822653/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4852787/500000000) (119985631/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-13703390089/5000000000) (-533659921/200000000) hT hi21 (by norm_num)
  have hY := iadd (-13654862219/5000000000) (-26563010419/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-222285879/625000000) (-584853367/2000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (88560247/1000000000) (924603211/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-179247091/400000000) (-761973861/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-966553421021/5000000000) (-482799338251/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4339981079/5000000000) (542755127/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (8132720323/2000000000) (24740804609/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1070577351/5000000000) (-1667687253/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (38522446913/10000000000) (9562784393/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-277857349/10000000000) (-182766677/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (92760577473/2500000000) (190651391279/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-381580639907/10000000000) (-371225076569/10000000000) g3 g4 (by norm_num)
  have hPR2 : (14644080949/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (16439295129/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1622799061/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (5037468613/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14644080949/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1622799061/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (17/32) (69/128) (3557/256) (3328827/16777216) (14644080949/10000000000) (1622799061/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp177 rp178 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt211.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt211.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt211.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt211.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3374647283/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3353183997/5000000000) := imul_px (-3374647283/5000000000) (-3353183997/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1378139453/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1338723937/10000000000) := imul_px (-1378139453/10000000000) (-1338723937/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1625352717/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1646816003/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1378139453/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1338723937/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp179 rp180 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt212.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt212.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt212.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt212.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4979329243/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2459581683/5000000000) := imul_px (-4979329243/10000000000) (-2459581683/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2387391413/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2444307113/10000000000) := imul_nn (2387391413/10000000000) (2444307113/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1728623809/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-10159571/62500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (25231299/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (138197897/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp181 rp182 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt213.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt213.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt213.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt213.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4309657327/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4374216869/10000000000) := imul_nn (4309657327/10000000000) (4374216869/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (224645987/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (371703369/2000000000) := imul_nn (224645987/1250000000) (371703369/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1290516759/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2748685509/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (175401241/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2964100021/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp183 rp184 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt214.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt214.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt214.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt214.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-246566201/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3879938161/10000000000) := imul_px (-246566201/625000000) (-3879938161/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1483136853/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1422113569/10000000000) := imul_px (-1483136853/10000000000) (-1422113569/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-682012849/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-282813163/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1323283003/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (385496613/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp185 rp186 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt215.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt215.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt215.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt215.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (14506531/40000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3689292097/10000000000) := imul_nn (14506531/40000000) (3689292097/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-24542201/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-924619413/10000000000) := imul_px (-24542201/250000000) (-924619413/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (565651763/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (511607889/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (341594963/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (617367039/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp187 rp188 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt216.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt216.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt216.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt216.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-44287753/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1046954007/10000000000) := imul_px (-44287753/400000000) (-1046954007/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (818319893/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3337889757/10000000000) := imul_nn (818319893/2500000000) (3337889757/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1155413227/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (755542719/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (722974907/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (988814199/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp189 rp190 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt217.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt217.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt217.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt217.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1353333583/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2637553749/10000000000) := imul_px (-1353333583/5000000000) (-2637553749/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-231820091/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-357462441/2000000000) := imul_px (-231820091/1250000000) (-357462441/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1551253939/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1126468311/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1760313807/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2167944591/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp191 rp192 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt218.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt218.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt218.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt218.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1832532003/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1899554607/10000000000) := imul_nn (1832532003/10000000000) (1899554607/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2425566197/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2357187751/10000000000) := imul_px (-2425566197/10000000000) (-2357187751/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (17579879/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (96635787/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-66525239/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4731079/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp193 rp194 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt219.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt219.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt219.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt219.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2401624801/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (617133707/2500000000) := imul_nn (2401624801/10000000000) (617133707/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (184579051/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (308198971/2000000000) := imul_nn (184579051/1250000000) (308198971/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (536580573/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (810405281/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (405690009/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (270350339/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp195 rp196 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt220.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt220.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt220.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt220.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-850918089/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-397064409/5000000000) := imul_px (-850918089/10000000000) (-397064409/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (256188827/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (163978779/625000000) := imul_nn (256188827/1000000000) (163978779/625000000) hp11 hs11 (by norm_num)
  have hS11 : (228998097/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1223746153/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (52707317/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3975412159/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp197 rp198 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt221.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt221.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt221.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt221.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-654219929/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2564079857/10000000000) := imul_px (-654219929/2500000000) (-2564079857/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (121430653/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (167634481/10000000000) := imul_nn (121430653/10000000000) (167634481/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-39244747/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-116587551/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3494698941/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (51788083/125000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp199 rp200 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt222.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt222.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt222.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt222.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1255025609/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-59647071/500000000) := imul_px (-1255025609/10000000000) (-59647071/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1097104877/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2129571009/10000000000) := imul_px (-1097104877/5000000000) (-2129571009/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2039920549/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1309528971/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1300489187/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2013475631/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp201 rp202 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt223.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt223.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt223.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt223.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1143300923/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1204196031/10000000000) := imul_nn (1143300923/10000000000) (1204196031/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1054781179/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1022970329/5000000000) := imul_px (-1054781179/5000000000) (-1022970329/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-448309813/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5266647/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-809073171/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-32465027/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp203 rp204 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt224.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt224.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt224.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt224.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1130498089/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (289201081/1250000000) := imul_nn (1130498089/5000000000) (289201081/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-124880311/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-25408607/1250000000) := imul_px (-124880311/5000000000) (-25408607/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (170547069/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (552068927/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1058833793/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-235733883/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp205 rp206 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt225.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt225.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt225.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt225.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (303820467/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1582007307/10000000000) := imul_nn (303820467/2000000000) (1582007307/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (77829473/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (323923523/2000000000) := imul_nn (77829473/500000000) (323923523/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2883478887/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (758056603/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (497755667/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (345970933/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp207 rp208 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt226.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt226.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt226.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt226.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-84403397/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-6251397/500000000) := imul_px (-84403397/5000000000) (-6251397/500000000) hp17 hc17 (by norm_num)
  have hi17 : (211729603/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (43351773/200000000) := imul_nn (211729603/1000000000) (43351773/200000000) hp17 hs17 (by norm_num)
  have hS17 : (2714672093/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (146610203/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2615051697/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1775736191/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp209 rp210 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1644187974479742581/40960000000000000) := imul_nn (10271297338150415387/256000000000000000) (1644187974479742581/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540731/1048576) (2560837/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2491/1024) (10053/1048576) (by norm_num) hx18
  have hc18r : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3763762771/5000000000) := cos_encl2 _ (2491/1024) (isub (-1530542339/2000000000) (-3763762771/5000000000) (imul_py (-7590293037/10000000000) (-37949721/50000000) pt227.1 hd18.1 (by norm_num)) (imul_px (-31209329/5000000000) (31209329/5000000000) pt227.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583334941/10000000000) := sin_encl2 _ (2491/1024) (iadd (6437495077/10000000000) (6583334941/10000000000) (imul_nn (3255132701/5000000000) (813820577/1250000000) pt227.2 hd18.1 (by norm_num)) (imul_nx (-2910813/400000000) (2910813/400000000) pt227.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3763762771/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583334941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-805592281/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1549440219/10000000000) := imul_px (-805592281/5000000000) (-1549440219/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1325072061/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (693020203/5000000000) := imul_nn (1325072061/10000000000) (693020203/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1103487531/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (264476857/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1970061879/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1234378197/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp253 rp254 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4187360283248347709/102400000000000000) := imul_nn (83707455738695971071/2048000000000000000) (4187360283248347709/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3327829/1048576) (3348651/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (815/256) (10411/1048576) (by norm_num) hx19
  have hc19r : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997303887/2000000000) := cos_encl2 _ (815/256) (isub (-624709361/625000000) (-1997303887/2000000000) (imul_py (-9991180837/10000000000) (-4995344187/5000000000) pt228.1 hd19.1 (by norm_num)) (imul_nx (-4168939/10000000000) (4168939/10000000000) pt228.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-320667317/10000000000) := sin_encl2 _ (815/256) (iadd (-519086957/10000000000) (-320667317/10000000000) (imul_py (-209943743/5000000000) (-104966697/2500000000) pt228.2 hd19.1 (by norm_num)) (imul_nx (-99199471/10000000000) (99199471/10000000000) pt228.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1997303887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-320667317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-510987433/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-997850389/5000000000) := imul_px (-510987433/2500000000) (-997850389/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-53074063/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-64081987/10000000000) := imul_px (-53074063/5000000000) (-64081987/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-940462201/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (60057039/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (239623477/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4873430801/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-55365083/10000000000) (54186787/1250000000) hM hS19 (by norm_num)
  have e2 := imul_nn (53220748653/10000000000) (33840955947/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-9708761227/2500000000) (-18959157391/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (7165169331/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (1887318213/625000000) := iadd (7165169331/5000000000) (1887318213/625000000) (iadd (5316538357/1000000000) (6811540619/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6530541053/5000000000) (1668137043/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-224634701/1000000000) (-27144847/156250000) hM hI19 (by norm_num)
  have f3 := icmul (-1008407197/5000000000) (-1217557753/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-2021250829/2000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (5931298447/10000000000) := isub (-2021250829/2000000000) (5931298447/10000000000) (isub (-5661905949/5000000000) (3914484053/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (180860383/2000000000) (23553327/250000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1474178747/10000000000) (-44477217/500000000) hT hi19 (by norm_num)
  have hY := iadd (-17808651/312500000) (2629437/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7096562531/2500000000) (-27703016317/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (580743/200000000) (12231913/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-1777198611/625000000) (-27732053467/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1931269374491/10000000000) (-1929360754489/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1355600357/1250000000) (6509971619/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (385042675877/10000000000) (197370876021/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-69102129/5000000000) (-69495651/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (384904471619/10000000000) (394672256391/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-53224219/200000000) (-2164298149/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (6181863539/5000000000) (20500062491/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-23161273441/10000000000) (-14528025227/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15992221799/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (32213048493/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (731637611/2000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (20085167927/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15992221799/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (731637611/2000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (69/128) (35/64) (56885/4096) (1715387/8388608) (15992221799/10000000000) (731637611/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (56885/4096) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56885/4096) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp177 rp178 h1 h2
  have hx2r : (3942967736609951139/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (3942967736609951139/409600000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3505599/1048576) (3510849/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1713/512) (2625/1048576) (by norm_num) hx2
  have hc2r : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9787311787/10000000000) := cos_encl2 _ (1713/512) (isub (-9797491047/10000000000) (-9787311787/10000000000) (imul_py (-244810419/250000000) (-4896193037/5000000000) pt229.1 hd2.1 (by norm_num)) (imul_nx (-5074287/10000000000) (5074287/10000000000) pt229.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2002441127/10000000000) := sin_encl2 _ (1713/512) (iadd (-256434507/1250000000) (-2002441127/10000000000) (imul_py (-253370221/1250000000) (-405391083/2000000000) pt229.2 hd2.1 (by norm_num)) (imul_nx (-1532143/625000000) (1532143/625000000) pt229.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9787311787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2002441127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3371405419/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6699425213/10000000000) := imul_px (-3371405419/5000000000) (-6699425213/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-352965747/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1370673057/10000000000) := imul_px (-352965747/2500000000) (-1370673057/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1628594581/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3300574787/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-352965747/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1370673057/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp179 rp180 h1 h2
  have hx3r : (6249456004083242053/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (6249456004083242053/409600000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2821811/1048576) (2829645/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5519/2048) (3917/1048576) (by norm_num) hx3
  have hc3r : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9002277713/10000000000) := cos_encl2 _ (5519/2048) (isub (-2258654929/2500000000) (-9002277713/10000000000) (imul_py (-9018480177/10000000000) (-2254604313/2500000000) pt230.1 hd3.1 (by norm_num)) (imul_px (-16139539/10000000000) (16139539/10000000000) pt230.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4354223061/10000000000) := sin_encl2 _ (5519/2048) (iadd (857363017/2000000000) (4354223061/10000000000) (imul_nn (540063/1250000) (2160267073/5000000000) pt230.2 hd3.1 (by norm_num)) (imul_nx (-6737783/2000000000) (6737783/2000000000) pt230.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9002277713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4354223061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4997028149/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-987316993/2000000000) := imul_px (-4997028149/10000000000) (-987316993/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1175381807/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2408311129/10000000000) := imul_nn (1175381807/5000000000) (2408311129/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1739838987/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-818005089/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (469450313/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (129704759/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp181 rp182 h1 h2
  have hx4r : (7885935473225192583/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (7885935473225192583/409600000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (211325/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (835/2048) (2435/524288) (by norm_num) hx4
  have hc4r : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367948349/400000000) := cos_encl2 _ (835/2048) (isub (1145222313/1250000000) (367948349/400000000) (imul_nn (2295048527/2500000000) (9180293121/10000000000) pt231.1 hd4.1 (by norm_num)) (imul_px (-4603901/2500000000) (4603901/2500000000) pt231.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (801552429/2000000000) := sin_encl2 _ (835/2048) (iadd (3922445583/10000000000) (801552429/2000000000) (imul_nn (3965082481/10000000000) (3965125247/10000000000) pt231.2 hd4.1 (by norm_num)) (imul_px (-21318449/5000000000) (21318449/5000000000) pt231.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (367948349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (801552429/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2146337827/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (217845723/500000000) := imul_nn (2146337827/5000000000) (217845723/500000000) hp4 hc4 (by norm_num)
  have hi4 : (1837829483/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (379650609/2000000000) := imul_nn (1837829483/10000000000) (379650609/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2552836667/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1360452141/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2776730109/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2935891117/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp183 rp184 h1 h2
  have hx5r : (18310575129752140959/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (18310575129752140959/819200000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3671919/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7183/2048) (5777/1048576) (by norm_num) hx5
  have hc5r : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318778741/10000000000) := cos_encl2 _ (7183/2048) (isub (-9358327121/10000000000) (-9318778741/10000000000) (imul_py (-2334655949/2500000000) (-4669241033/5000000000) pt232.1 hd5.1 (by norm_num)) (imul_nx (-788133/400000000) (788133/400000000) pt232.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11015067/31250000) := sin_encl2 _ (7183/2048) (iadd (-906943927/2500000000) (-11015067/31250000) (imul_py (-3576325713/10000000000) (-715254287/2000000000) pt232.2 hd5.1 (by norm_num)) (imul_nx (-10289999/2000000000) (10289999/2000000000) pt232.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318778741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-11015067/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-982539183/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3864645027/10000000000) := imul_px (-982539183/2500000000) (-3864645027/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-76176687/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-365449809/2500000000) := imul_px (-76176687/500000000) (-365449809/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-275464013/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-228748149/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1253196369/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1474091881/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp185 rp186 h1 h2
  have hx6r : (20384847481396955617/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (20384847481396955617/819200000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3163539/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6185/1024) (3181/524288) (by norm_num) hx6
  have hc6r : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860230201/5000000000) := cos_encl2 _ (6185/1024) (isub (9691066909/10000000000) (4860230201/5000000000) (imul_nn (2426418583/2500000000) (9705852979/10000000000) pt233.1 hd6.1 (by norm_num)) (imul_nx (-14607423/10000000000) (14607423/10000000000) pt233.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469728543/2000000000) := sin_encl2 _ (6185/1024) (iadd (-308307901/1250000000) (-469728543/2000000000) (imul_py (-2407575119/10000000000) (-601882701/2500000000) pt233.2 hd6.1 (by norm_num)) (imul_px (-58888089/10000000000) (58888089/10000000000) pt233.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860230201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469728543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3637641879/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (925027909/2500000000) := imul_nn (3637641879/10000000000) (925027909/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-187772777/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-881587257/10000000000) := imul_px (-187772777/2000000000) (-881587257/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1130160907/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2556370891/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (78583121/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (37031539/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp187 rp188 h1 h2
  have hx7r : (22138619765791669883/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (22138619765791669883/819200000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1983841/1048576) (1997471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (243/128) (6815/1048576) (by norm_num) hx7
  have hc7r : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578251137/5000000000) := cos_encl2 _ (243/128) (isub (-3279641337/10000000000) (-1578251137/5000000000) (imul_py (-321810579/1000000000) (-3218037821/10000000000) pt234.1 hd7.1 (by norm_num)) (imul_px (-61535547/10000000000) (61535547/10000000000) pt234.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (296529879/312500000) := sin_encl2 _ (243/128) (iadd (2361731337/2500000000) (296529879/312500000) (imul_nn (9467840753/10000000000) (9468040723/10000000000) pt234.2 hd7.1 (by norm_num)) (imul_nx (-4183081/2000000000) (4183081/2000000000) pt234.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1578251137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (296529879/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1148856647/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-68064861/625000000) := imul_px (-1148856647/10000000000) (-68064861/625000000) hp7 hc7 (by norm_num)
  have hi7 : (1629661201/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (26591811/80000000) := imul_nn (1629661201/5000000000) (26591811/80000000) hp7 hs7 (by norm_num)
  have hS7 : (1111465167/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (293466623/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1786827443/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3916480999/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp189 rp190 h1 h2
  have hx8r : (23657806419680856677/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (23657806419680856677/819200000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (245525/65536) (246443/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (7687/2048) (459/65536) (by norm_num) hx8
  have hc8r : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8145581999/10000000000) := cos_encl2 _ (7687/2048) (isub (-8226237013/10000000000) (-8145581999/10000000000) (imul_py (-4093004947/5000000000) (-4092904559/5000000000) pt235.1 hd8.1 (by norm_num)) (imul_nx (-40227119/10000000000) (40227119/10000000000) pt235.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5686152289/10000000000) := sin_encl2 _ (7687/2048) (iadd (-725119907/1250000000) (-5686152289/10000000000) (imul_py (-5743626209/10000000000) (-717935667/1250000000) pt235.2 hd8.1 (by norm_num)) (imul_nx (-57333047/10000000000) (57333047/10000000000) pt235.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8145581999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5686152289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2681510353/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-653107337/2500000000) := imul_px (-2681510353/10000000000) (-653107337/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1890941421/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1823647607/10000000000) := imul_px (-1890941421/10000000000) (-1823647607/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-785022593/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1145096233/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (336542693/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (130802087/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp191 rp192 h1 h2
  have hx9r : (6249456004085881517/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (6249456004085881517/204800000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2821811/524288) (2829645/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5519/1024) (3917/524288) (by norm_num) hx9
  have hc9r : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6324818583/10000000000) := cos_encl2 _ (5519/1024) (isub (3104100203/5000000000) (6324818583/10000000000) (imul_nn (195825689/312500000) (6266596941/10000000000) pt236.1 hd9.1 (by norm_num)) (imul_nx (-29110821/5000000000) (29110821/5000000000) pt236.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3872947271/5000000000) := sin_encl2 _ (5519/1024) (iadd (-1567949717/2000000000) (-3872947271/5000000000) (imul_py (-7792930309/10000000000) (-3896356409/5000000000) pt236.2 hd9.1 (by norm_num)) (imul_px (-11704569/2500000000) (11704569/2500000000) pt236.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6324818583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3872947271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1866870303/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (967435407/5000000000) := imul_nn (1866870303/10000000000) (967435407/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2398313963/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2329270891/10000000000) := imul_px (-2398313963/10000000000) (-2329270891/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (296825117/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (789774581/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-357800249/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-236437499/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp193 rp194 h1 h2
  have hx10r : (2619651060298261247/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (2619651060298261247/81920000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (294769/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1167/2048) (3983/524288) (by norm_num) hx10
  have hc10r : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4230471317/5000000000) := cos_encl2 _ (1167/2048) (isub (4189365389/5000000000) (4230471317/5000000000) (imul_nn (4209857609/5000000000) (4209979097/5000000000) pt237.1 hd10.1 (by norm_num)) (imul_px (-1024611/250000000) (1024611/250000000) pt237.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5458806667/10000000000) := sin_encl2 _ (1167/2048) (iadd (5330718653/10000000000) (5458806667/10000000000) (imul_nn (269734241/500000000) (10789681/20000000) pt237.2 hd10.1 (by norm_num)) (imul_px (-63966167/10000000000) (63966167/10000000000) pt237.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4230471317/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5458806667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2378499119/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2445437131/10000000000) := imul_nn (2378499119/10000000000) (2445437131/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (302649887/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (197217513/1250000000) := imul_nn (302649887/2000000000) (197217513/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (668831059/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (50550183/156250000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (797648937/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (268260521/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp195 rp196 h1 h2
  have hx11r : (13640427259308203309/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (13640427259308203309/409600000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1977503/1048576) (1994593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3879/2048) (8545/1048576) (by norm_num) hx11
  have hc11r : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549545409/5000000000) := cos_encl2 _ (3879/2048) (isub (-1626869103/5000000000) (-1549545409/5000000000) (imul_py (-3176467249/10000000000) (-127054471/400000000) pt238.1 hd11.1 (by norm_num)) (imul_px (-77270957/10000000000) (77270957/10000000000) pt238.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (475398841/500000000) := sin_encl2 _ (3879/2048) (iadd (4727945487/5000000000) (475398841/500000000) (imul_nn (9481776473/10000000000) (9482091321/10000000000) pt238.2 hd11.1 (by norm_num)) (imul_nx (-25885499/10000000000) (25885499/10000000000) pt238.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1549545409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (475398841/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-446660049/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-417534537/5000000000) := imul_px (-446660049/5000000000) (-417534537/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2547947959/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (326304171/1250000000) := imul_nn (2547947959/10000000000) (326304171/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (891002069/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1200071319/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (104549903/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3951735973/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp197 rp198 h1 h2
  have hx12r : (28270782954627415751/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (28270782954627415751/819200000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3244611/1048576) (3261885/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3177/1024) (8637/1048576) (by norm_num) hx12
  have hc12r : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988820099/10000000000) := cos_encl2 _ (3177/1024) (isub (-9995591037/10000000000) (-9988820099/10000000000) (imul_py (-1998475011/2000000000) (-9992036081/10000000000) pt239.1 hd12.1 (by norm_num)) (imul_px (-1607991/5000000000) (1607991/5000000000) pt239.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472742691/10000000000) := sin_encl2 _ (3177/1024) (iadd (61623471/2000000000) (472742691/10000000000) (imul_nn (1952117/50000000) (195218323/5000000000) pt239.2 hd12.1 (by norm_num)) (imul_nx (-16461209/2000000000) (16461209/2000000000) pt239.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9988820099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (472742691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2618560311/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2566472733/10000000000) := imul_px (-2618560311/10000000000) (-2566472733/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (15833197/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (15480641/1250000000) := imul_nn (15833197/2000000000) (15480641/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-836556173/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-33266019/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3424762881/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4075581101/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp199 rp200 h1 h2
  have hx13r : (29181428839829234823/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (29181428839829234823/819200000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4410165/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8631/2048) (8907/1048576) (by norm_num) hx13
  have hc13r : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-940438223/2000000000) := cos_encl2 _ (8631/2048) (isub (-4851613681/10000000000) (-940438223/2000000000) (imul_py (-4776988569/10000000000) (-4776816227/10000000000) pt240.1 hd13.1 (by norm_num)) (imul_nx (-9328139/1250000000) (9328139/1250000000) pt240.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8744342001/10000000000) := sin_encl2 _ (8631/2048) (iadd (-1765162807/2000000000) (-8744342001/10000000000) (imul_py (-2196309123/2500000000) (-1098114943/1250000000) pt240.2 hd13.1 (by norm_num)) (imul_nx (-40577543/10000000000) (40577543/10000000000) pt240.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-940438223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8744342001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-152163813/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1156411057/10000000000) := imul_px (-152163813/1250000000) (-1156411057/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2162569/9765625) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2150498253/10000000000) := imul_px (-2162569/9765625) (-2150498253/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2053866677/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-41335661/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (48411689/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (60158839/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp201 rp202 h1 h2
  have hx14r : (375306940487776483/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (375306940487776483/10240000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5489043/1048576) (5507693/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10739/2048) (9325/1048576) (by norm_num) hx14
  have hc14r : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142902451/10000000000) := cos_encl2 _ (10739/2048) (isub (2494678371/5000000000) (5142902451/10000000000) (imul_nn (5066029429/10000000000) (1266557441/2500000000) pt241.1 hd14.1 (by norm_num)) (imul_nx (-76672687/10000000000) (76672687/10000000000) pt241.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2144070531/2500000000) := sin_encl2 _ (10739/2048) (iadd (-8666731147/10000000000) (-2144070531/2500000000) (imul_py (-8621677099/10000000000) (-2155334043/2500000000) pt241.2 hd14.1 (by norm_num)) (imul_px (-1407939/312500000) (1407939/312500000) pt241.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5142902451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2144070531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (460273/3906250) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1239863727/10000000000) := imul_nn (460273/3906250) (1239863727/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2089397121/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2025396087/10000000000) := imul_px (-2089397121/10000000000) (-2025396087/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-875567797/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3315097/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6868007/78125000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-100313239/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp203 rp204 h1 h2
  have hx15r : (30809487137929160167/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (30809487137929160167/819200000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3246983/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6351/1024) (4729/524288) (by norm_num) hx15
  have hc15r : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987242251/5000000000) := cos_encl2 _ (6351/1024) (isub (9959476231/10000000000) (4987242251/5000000000) (imul_nn (9966777639/10000000000) (4983591547/5000000000) pt242.1 hd15.1 (by norm_num)) (imul_nx (-228169/312500000) (228169/312500000) pt242.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719546599/10000000000) := sin_encl2 _ (6351/1024) (iadd (-899384557/10000000000) (-719546599/10000000000) (imul_py (-809482043/10000000000) (-809449113/10000000000) pt242.2 hd15.1 (by norm_num)) (imul_px (-44951257/5000000000) (44951257/5000000000) pt242.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4987242251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-719546599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2264964219/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (579220733/2500000000) := imul_nn (2264964219/10000000000) (579220733/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-208909917/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-40909463/2500000000) := imul_px (-208909917/10000000000) (-40909463/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (694698211/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2234005507/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1088014813/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-263951091/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp205 rp206 h1 h2
  have hx16r : (15771870946455652717/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (15771870946455652717/409600000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (845301/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (835/1024) (9739/1048576) (by norm_num) hx16
  have hc16r : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6923173669/10000000000) := cos_encl2 _ (835/1024) (isub (1696910837/2500000000) (6923173669/10000000000) (imul_nn (6855260661/10000000000) (1713889089/2500000000) pt243.1 hd16.1 (by norm_num)) (imul_px (-67617313/10000000000) (67617313/10000000000) pt243.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835968919/2500000000) := sin_encl2 _ (835/1024) (iadd (7216215123/10000000000) (1835968919/2500000000) (imul_nn (3639944197/5000000000) (1456040481/2000000000) pt243.2 hd16.1 (by norm_num)) (imul_px (-63673271/10000000000) (63673271/10000000000) pt243.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6923173669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1835968919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (372525139/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (310627253/2000000000) := imul_nn (372525139/2500000000) (310627253/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (3168371/20000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (411879009/2500000000) := imul_nn (3168371/20000000) (411879009/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1439748489/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (946785443/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (496170687/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (276712989/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp207 rp208 h1 h2
  have hx17r : (8058367053829218763/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (8058367053829218763/204800000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1728433/1048576) (1748047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3395/2048) (9807/1048576) (by norm_num) hx17
  have hc17r : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774879417/10000000000) := cos_encl2 _ (3395/2048) (isub (-240316233/2500000000) (-774879417/10000000000) (imul_py (-868091159/10000000000) (-86805319/1000000000) pt244.1 hd17.1 (by norm_num)) (imul_px (-93173773/10000000000) (93173773/10000000000) pt244.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246296077/1250000000) := sin_encl2 _ (3395/2048) (iadd (1244211867/1250000000) (1246296077/1250000000) (imul_nn (9961813919/10000000000) (9962249633/10000000000) pt244.2 hd17.1 (by norm_num)) (imul_nx (-8118983/10000000000) (8118983/10000000000) pt244.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-774879417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1246296077/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-1630589/78125000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-41140743/2500000000) := imul_px (-1630589/78125000) (-41140743/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (211388971/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1082411999/5000000000) := imul_nn (211388971/1000000000) (1082411999/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1335390793/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (9056447/25000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2610060397/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3548388943/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp209 rp210 h1 h2
  have hx18r : (4110469936196745431/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (4110469936196745431/102400000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2560689/1048576) (2580815/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5021/2048) (10063/1048576) (by norm_num) hx18
  have hc18r : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-306058091/400000000) := cos_encl2 _ (5021/2048) (isub (-7773972173/10000000000) (-306058091/400000000) (imul_py (-1928222453/2500000000) (-1928133659/2500000000) pt245.1 hd18.1 (by norm_num)) (imul_px (-61082361/10000000000) (61082361/10000000000) pt245.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438870449/10000000000) := sin_encl2 _ (5021/2048) (iadd (1258107769/2000000000) (6438870449/10000000000) (imul_nn (6364558097/10000000000) (6364851197/10000000000) pt245.2 hd18.1 (by norm_num)) (imul_nx (-18504813/2500000000) (18504813/2500000000) pt245.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-306058091/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6438870449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-409178617/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-393737219/2500000000) := imul_px (-409178617/2500000000) (-393737219/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (129482309/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1355625179/10000000000) := imul_nn (129482309/1000000000) (1355625179/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (517033559/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (511907481/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3904883487/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2452007061/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp253 rp254 h1 h2
  have hx19r : (33498882265965882123/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (33498882265965882123/819200000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1673935/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6559/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4987437071/5000000000) := cos_encl2 _ (6559/2048) (isub (-4993694273/5000000000) (-4987437071/5000000000) (imul_py (-1247671737/1250000000) (-1247611099/1250000000) pt246.1 hd19.1 (by norm_num)) (imul_nx (-120293/200000000) (120293/200000000) pt246.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102324947/2000000000) := sin_encl2 _ (6559/2048) (iadd (-44279301/625000000) (-102324947/2000000000) (imul_py (-610061601/10000000000) (-12200639/200000000) pt246.2 hd19.1 (by norm_num)) (imul_nx (-19681443/2000000000) (19681443/2000000000) pt246.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4987437071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-102324947/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2042321739/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1993373589/10000000000) := imul_px (-2042321739/10000000000) (-1993373589/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-28974967/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-102242817/10000000000) := imul_px (-28974967/2000000000) (-102242817/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1008254621/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (10851267/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (940002163/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (960354261/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp255 rp256 h1 h2
  have hx20r : (34082446076213038473/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (10655819697034733059/256000000000000000) := imul_nn (34082446076213038473/819200000000000000) (10655819697034733059/256000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2047571/524288) (2058157/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8019/2048) (5293/524288) (by norm_num) hx20
  have hc20r : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7080732341/10000000000) := cos_encl2 _ (8019/2048) (isub (-1444444813/2000000000) (-7080732341/10000000000) (imul_py (-715166043/1000000000) (-893911997/1250000000) pt247.1 hd20.1 (by norm_num)) (imul_nx (-14112727/2000000000) (14112727/2000000000) pt247.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3458494759/5000000000) := sin_encl2 _ (8019/2048) (iadd (-882718283/1250000000) (-3458494759/5000000000) (imul_py (-6989545987/10000000000) (-1397837959/2000000000) pt247.2 hd20.1 (by norm_num)) (imul_nx (-72200277/10000000000) (72200277/10000000000) pt247.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7080732341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3458494759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1436596681/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-275173797/2000000000) := imul_px (-1436596681/10000000000) (-275173797/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-702337753/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-672025921/5000000000) := imul_px (-702337753/5000000000) (-672025921/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1222425651/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-26432253/200000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1177666573/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3457719463/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (149713933/2500000000) (8804091/78125000) hM hS20 (by norm_num)
  have e2 := imul_nn (32710724123/10000000000) (48043391133/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (-1436596681/500000000) (-275173797/100000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (915529247/2000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (21652935081/10000000000) := iadd (915529247/2000000000) (21652935081/10000000000) (iadd (6661915971/2000000000) (49170314781/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16985031409/5000000000) (-18354476463/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-318758513/2000000000) (-1067260331/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-702337753/250000000) (-672025921/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (-6021765647/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (5666413111/5000000000) := isub (-6021765647/10000000000) (5666413111/5000000000) (isub (-32902802487/10000000000) (-8380341949/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (623440633/10000000000) (662181283/10000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-3903461543/2000000000) (-18666110603/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-9446933541/5000000000) (-450098233/250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9980418739/5000000000) (-19107985159/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (60902349/1000000000) (647467617/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-4121661019/2000000000) (-19717008649/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1933100738527/10000000000) (-1931191249489/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10849952697/10000000000) (13026123047/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (265706614427/10000000000) (277708610501/10000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-1829747599/10000000000) (-145828989/1000000000) hwi hi20 (by norm_num)
  have hZ := iadd (65969216707/2500000000) (276250320611/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-935664257/5000000000) (-74640567/500000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (64890528903/2500000000) (67884481451/2500000000) hw hi20 (by norm_num)
  have hZI := isub (-136704627159/5000000000) (-32631865869/1250000000) g3 g4 (by norm_num)
  have hPR2 : (183488723/125000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (258007293/80000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (53950669/200000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (5137312477/2500000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (183488723/125000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (53950669/200000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (69/128) (35/64) (3557/256) (834303/4194304) (183488723/125000000) (53950669/200000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

end RB2_H_c29
end EM

#print axioms EM.RB2_H_c29.tile0
#print axioms EM.RB2_H_c29.tile1
#print axioms EM.RB2_H_c29.tile2
#print axioms EM.RB2_H_c29.tile3
#print axioms EM.RB2_H_c29.tile4
#print axioms EM.RB2_H_c29.tile5
#print axioms EM.RB2_H_c29.tile6
#print axioms EM.RB2_H_c29.tile7
#print axioms EM.RB2_H_c29.tile8
#print axioms EM.RB2_H_c29.tile9
