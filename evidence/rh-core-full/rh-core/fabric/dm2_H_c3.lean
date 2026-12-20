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
namespace RB2_H_c3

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

theorem pt0 : ((-6841389121/10000000000) ≤ Real.cos (595/256) ∧ Real.cos (595/256) ≤ (-21379341/31250000)) ∧ ((7293517319/10000000000) ≤ Real.sin (595/256) ∧ Real.sin (595/256) ≤ (182337933/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-31953949/500000000) ≤ Real.cos (595/128) ∧ Real.cos (595/128) ≤ (-639078979/10000000000)) ∧ ((-997955801/1000000000) ≤ Real.sin (595/128) ∧ Real.sin (595/128) ≤ (-9979558009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((4210166513/10000000000) ≤ Real.cos (2327/2048) ∧ Real.cos (2327/2048) ≤ (2105083257/5000000000)) ∧ ((9070529087/10000000000) ≤ Real.sin (2327/2048) ∧ Real.sin (2327/2048) ≤ (141727017/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 4 4 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 3 4 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-7832689711/10000000000) ≤ Real.cos (1265/512) ∧ Real.cos (1265/512) ≤ (-783268971/1000000000)) ∧ ((621682973/1000000000) ≤ Real.sin (1265/512) ∧ Real.sin (1265/512) ≤ (6216829731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt13 : ((1298400181/5000000000) ≤ Real.cos (2679/2048) ∧ Real.cos (2679/2048) ≤ (2596800363/10000000000)) ∧ ((965694713/1000000000) ≤ Real.sin (2679/2048) ∧ Real.sin (2679/2048) ≤ (9656947131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt14 : ((2265450027/10000000000) ≤ Real.cos (10119/2048) ∧ Real.cos (10119/2048) ≤ (566362507/2500000000)) ∧ ((-9740006991/10000000000) ≤ Real.sin (10119/2048) ∧ Real.sin (10119/2048) ≤ (-974000699/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt15 : ((47290263/500000000) ≤ Real.cos (3023/2048) ∧ Real.cos (3023/2048) ≤ (945805261/10000000000)) ∧ ((9955172143/10000000000) ≤ Real.sin (3023/2048) ∧ Real.sin (3023/2048) ≤ (622198259/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((-846449643/1000000000) ≤ Real.cos (1321/512) ∧ Real.cos (1321/512) ≤ (-8464496429/10000000000)) ∧ ((5324687803/10000000000) ≤ Real.sin (1321/512) ∧ Real.sin (1321/512) ≤ (1331171951/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp17 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt19 : ((887458271/10000000000) ≤ Real.cos (3035/2048) ∧ Real.cos (3035/2048) ≤ (27733071/312500000)) ∧ ((1245067881/1250000000) ≤ Real.sin (3035/2048) ∧ Real.sin (3035/2048) ≤ (9960543049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp20 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt22 : ((108238499/250000000) ≤ Real.cos (1321/256) ∧ Real.cos (1321/256) ≤ (4329539961/10000000000)) ∧ ((-450708009/500000000) ≤ Real.sin (1321/256) ∧ Real.sin (1321/256) ≤ (-9014160179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp23 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt25 : ((-794974027/5000000000) ≤ Real.cos (443/256) ∧ Real.cos (443/256) ≤ (-1589948053/10000000000)) ∧ ((9872794193/10000000000) ≤ Real.sin (443/256) ∧ Real.sin (443/256) ≤ (4936397097/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp26 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt28 : ((-3027433473/5000000000) ≤ Real.cos (8319/2048) ∧ Real.cos (8319/2048) ≤ (-1210973389/2000000000)) ∧ ((-7958554283/10000000000) ≤ Real.sin (8319/2048) ∧ Real.sin (8319/2048) ≤ (-3979277141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt31 : ((9689168297/10000000000) ≤ Real.cos (3089/512) ∧ Real.cos (3089/512) ≤ (4844584149/5000000000)) ∧ ((-1236933477/5000000000) ≤ Real.sin (3089/512) ∧ Real.sin (3089/512) ≤ (-2473866953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp32 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((-353257849/400000000) ≤ Real.cos (2717/1024) ∧ Real.cos (2717/1024) ≤ (-551965389/625000000)) ∧ ((4691008163/10000000000) ≤ Real.sin (2717/1024) ∧ Real.sin (2717/1024) ≤ (1172752041/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-268566937/10000000000) ≤ Real.cos (409/256) ∧ Real.cos (409/256) ≤ (-33570867/1250000000)) ∧ ((9996392939/10000000000) ≤ Real.sin (409/256) ∧ Real.sin (409/256) ≤ (499819647/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((2799444241/5000000000) ≤ Real.cos (2717/512) ∧ Real.cos (2717/512) ≤ (5598888483/10000000000)) ∧ ((-8285677267/10000000000) ≤ Real.sin (2717/512) ∧ Real.sin (2717/512) ≤ (-4142838633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-3236591907/10000000000) ≤ Real.cos (973/512) ∧ Real.cos (973/512) ≤ (-1618295953/5000000000)) ∧ ((1892347461/2000000000) ≤ Real.sin (973/512) ∧ Real.sin (973/512) ≤ (4730868653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-4452132643/10000000000) ≤ Real.cos (4353/1024) ∧ Real.cos (4353/1024) ≤ (-2226066321/5000000000)) ∧ ((-4477122819/5000000000) ≤ Real.sin (4353/1024) ∧ Real.sin (4353/1024) ≤ (-8954245637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((4994959911/5000000000) ≤ Real.cos (1597/256) ∧ Real.cos (1597/256) ≤ (9989919823/10000000000)) ∧ ((-224444841/5000000000) ≤ Real.sin (1597/256) ∧ Real.sin (1597/256) ≤ (-448889681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-1057633107/10000000000) ≤ Real.cos (1717/1024) ∧ Real.cos (1717/1024) ≤ (-528816553/5000000000)) ∧ ((2485978331/2500000000) ≤ Real.sin (1717/1024) ∧ Real.sin (1717/1024) ≤ (397756533/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-1134331871/1250000000) ≤ Real.cos (2773/1024) ∧ Real.cos (2773/1024) ≤ (-9074654967/10000000000)) ∧ ((2100633073/5000000000) ≤ Real.sin (2773/1024) ∧ Real.sin (2773/1024) ≤ (4201266147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-1135286863/10000000000) ≤ Real.cos (1725/1024) ∧ Real.cos (1725/1024) ≤ (-567643431/5000000000)) ∧ ((9935347187/10000000000) ≤ Real.sin (1725/1024) ∧ Real.sin (1725/1024) ≤ (2483836797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((3234936277/5000000000) ≤ Real.cos (2773/512) ∧ Real.cos (2773/512) ≤ (1293974511/2000000000)) ∧ ((-381250407/500000000) ≤ Real.sin (2773/512) ∧ Real.sin (2773/512) ≤ (-7625008139/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-4408517771/10000000000) ≤ Real.cos (519/256) ∧ Real.cos (519/256) ≤ (-440851777/1000000000)) ∧ ((2243949797/2500000000) ≤ Real.sin (519/256) ∧ Real.sin (519/256) ≤ (8975799189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-3143870123/10000000000) ≤ Real.cos (2249/512) ∧ Real.cos (2249/512) ≤ (-1571935061/5000000000)) ∧ ((-9492948997/10000000000) ≤ Real.sin (2249/512) ∧ Real.sin (2249/512) ≤ (-2373237249/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((9940776961/10000000000) ≤ Real.cos (223/2048) ∧ Real.cos (223/2048) ≤ (4970388481/5000000000)) ∧ ((1086716803/10000000000) ≤ Real.sin (223/2048) ∧ Real.sin (223/2048) ≤ (271679201/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-1152798899/1250000000) ≤ Real.cos (5621/2048) ∧ Real.cos (5621/2048) ≤ (-9222391191/10000000000)) ∧ ((3866199777/10000000000) ≤ Real.sin (5621/2048) ∧ Real.sin (5621/2048) ≤ (1933099889/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-1705533041/10000000000) ≤ Real.cos (223/128) ∧ Real.cos (223/128) ≤ (-21319163/125000000)) ∧ ((9853484513/10000000000) ≤ Real.sin (223/128) ∧ Real.sin (223/128) ≤ (4926742257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((438156241/625000000) ≤ Real.cos (5621/1024) ∧ Real.cos (5621/1024) ≤ (7010499857/10000000000)) ∧ ((-3565560677/5000000000) ≤ Real.sin (5621/1024) ∧ Real.sin (5621/1024) ≤ (-7131121353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-1288572851/2500000000) ≤ Real.cos (2163/1024) ∧ Real.cos (2163/1024) ≤ (-5154291403/10000000000)) ∧ ((4284661017/5000000000) ≤ Real.sin (2163/1024) ∧ Real.sin (2163/1024) ≤ (1713864407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-139492831/625000000) ≤ Real.cos (4595/1024) ∧ Real.cos (4595/1024) ≤ (-446377059/2000000000)) ∧ ((-4873876487/5000000000) ≤ Real.sin (4595/1024) ∧ Real.sin (4595/1024) ≤ (-9747752973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((391093081/400000000) ≤ Real.cos (433/2048) ∧ Real.cos (433/2048) ≤ (4888663513/5000000000)) ∧ ((131158841/625000000) ≤ Real.sin (433/2048) ∧ Real.sin (433/2048) ≤ (2098541457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (197/16) ≤ t) (h4 : t ≤ (1603/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (197/16) ≤ t ∧ t ≤ (1603/128) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (68274997285062879/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (555557465219508451/64000000000000000) := imul_nn (68274997285062879/8000000000000000) (555557465219508451/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1180191/524288) (1256929/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (595/256) (38369/524288) (by norm_num) hx2
  have hc2r : (-1475030207/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3144653393/5000000000) := cos_encl2 _ (595/256) (isub (-1475030207/2000000000) (-3144653393/5000000000) (imul_py (-6841389121/10000000000) (-68230687/100000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-266880957/5000000000) (266880957/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1354662473/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (7794191109/10000000000) := sin_encl2 _ (595/256) (iadd (1354662473/2000000000) (7794191109/10000000000) (imul_nn (3636993077/5000000000) (182337933/250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-500673789/10000000000) (500673789/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1475030207/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3144653393/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1354662473/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7794191109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2192646111/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3144652643/10000000000) := imul_px (-2192646111/5000000000) (-3144652643/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (27093243/80000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4634455007/10000000000) := imul_nn (27093243/80000000) (4634455007/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2807353889/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6855347357/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (27093243/80000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4634455007/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (108213310433717033/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1761075498736405397/128000000000000000) := imul_nn (108213310433717033/8000000000000000) (1761075498736405397/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (503469/524288) (624979/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (551/512) (60755/524288) (by norm_num) hx3
  have hc3r : (369521619/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1441733593/2500000000) := cos_encl2 _ (551/512) (isub (369521619/1000000000) (1441733593/2500000000) (imul_nn (471513909/1000000000) (296688217/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-10199229/100000000) (10199229/100000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2048071837/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351558727/10000000000) := sin_encl2 _ (551/512) (iadd (2048071837/2500000000) (9351558727/10000000000) (imul_nn (1092796953/1250000000) (8801470451/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-137522069/2500000000) (137522069/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (369521619/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1441733593/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2048071837/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9351558727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (153967277/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (158119067/625000000) := imul_nn (153967277/1250000000) (158119067/625000000) hp3 hc3 (by norm_num)
  have hi3 : (2730761309/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (256403081/625000000) := imul_nn (2730761309/10000000000) (256403081/625000000) hp3 hs3 (by norm_num)
  have hS3 : (3423222997/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9385252429/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1529354171/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8736904303/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (136549994570217363/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (111111493043830517/6400000000000000) := imul_nn (136549994570217363/8000000000000000) (111111493043830517/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1180191/262144) (1256929/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (595/128) (38369/262144) (by norm_num) hx4
  have hc4r : (-6561713/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (828435709/10000000000) := cos_encl2 _ (595/128) (isub (-6561713/31250000) (828435709/10000000000) (imul_py (-31953949/500000000) (-632233471/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-73033459/500000000) (73033459/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-10073097521/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889561129/5000000000) := sin_encl2 _ (595/128) (iadd (-10073097521/10000000000) (-4889561129/5000000000) (imul_py (-997955801/1000000000) (-9872661769/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-93539511/10000000000) (93539511/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-6561713/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (828435709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-10073097521/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4889561129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-371186691/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (292896373/10000000000) := imul_px (-371186691/5000000000) (292896373/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3561379223/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1222389699/5000000000) := imul_px (-3561379223/10000000000) (-1222389699/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1526018153/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4839074401/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2556037461/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1258424981/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (317059268749333899/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (257992897363328897/12800000000000000) := imul_nn (317059268749333899/16000000000000000) (257992897363328897/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1013257/1048576) (1369591/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2327/2048) (178167/1048576) (by norm_num) hx5
  have hc5r : (2608188193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5751369971/10000000000) := cos_encl2 _ (2327/2048) (isub (2608188193/10000000000) (5751369971/10000000000) (imul_nn (82987833/200000000) (2105083257/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1541203457/10000000000) (1541203457/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4112115179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (489294617/500000000) := sin_encl2 _ (2327/2048) (iadd (4112115179/5000000000) (489294617/500000000) (imul_nn (893959361/1000000000) (141727017/156250000) pt9.2 hd5.1 (by norm_num)) (imul_px (-178840813/2500000000) (178840813/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2608188193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5751369971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4112115179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (489294617/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (32602331/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (53751923/312500000) := imul_nn (32602331/625000000) (53751923/312500000) hp5 hc5 (by norm_num)
  have hi5 : (1644844993/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1463332831/5000000000) := imul_nn (1644844993/10000000000) (1463332831/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1656427477/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5699105169/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2100441227/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9218790567/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-569910517/2000000000) (0) hM hS5 (by norm_num)
  have e2 := imul_nn (25861682607/5000000000) (28862736873/2500000000) hT hI5 (by norm_num)
  have e3 := icmul (32602331/125000000) (53751923/62500000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (51481999109/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (31012813793/2500000000) := iadd (51481999109/10000000000) (31012813793/2500000000) (iadd (48873812629/10000000000) (28862736873/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40789526621/5000000000) (7137238739/500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1152348821/5000000000) (0) hM hI5 (by norm_num)
  have f3 := icmul (1644844993/2000000000) (1463332831/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (16736431233/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (136825247457/10000000000) := isub (16736431233/2500000000) (136825247457/10000000000) (isub (40789526621/5000000000) (72524736211/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-53751923/1250000000) (0) hM hr5 (by norm_num)
  have u2 := imul_nn (2531519247/1250000000) (18325957251/5000000000) hT hi5 (by norm_num)
  have hY := iadd (619441831/312500000) (18325957251/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6422659207/10000000000) (21541083143/10000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-45729151/625000000) (0) hM hi5 (by norm_num)
  have hYI := isub (6422659207/10000000000) (22272749559/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-314172973633/2000000000) (-38809/256) hm hsq (by norm_num)
  have hwi := imul_nn (197/32) (1603/128) hT h2s (by norm_num)
  have g1 := imul_py (-270198423799/10000000000) (-39539495743/5000000000) hw hr5 (by norm_num)
  have g2 := imul_nn (2531519247/2500000000) (18325957251/5000000000) hwi hi5 (by norm_num)
  have hZ := iadd (-260072346811/10000000000) (-5303384623/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3211329603/10000000000) (21541083143/10000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-459739626931/10000000000) (-249354645833/10000000000) hw hi5 (by norm_num)
  have hZI := isub (63141493859/2500000000) (240640355037/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3602687843/1250000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (113433067927/10000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2400751323/400000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (70817631511/5000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3602687843/1250000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2400751323/400000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (3/4) (1) (1603/128) (627195/2097152) (3602687843/1250000000) (2400751323/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (1603/128) ≤ t) (h4 : t ≤ (815/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1603/128) ≤ t ∧ t ≤ (815/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (555557465218049721/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (56491495215707971/6400000000000000) := imul_nn (555557465218049721/64000000000000000) (56491495215707971/6400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2513855/1048576) (2667585/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1265/512) (76865/1048576) (by norm_num) hx2
  have hc2r : (-4144204647/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7355925639/10000000000) := cos_encl2 _ (1265/512) (isub (-4144204647/5000000000) (-7355925639/10000000000) (imul_py (-7832689711/10000000000) (-3905822611/5000000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-455719583/10000000000) (455719583/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5625957787/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (6790998599/10000000000) := sin_encl2 _ (1265/512) (iadd (5625957787/10000000000) (6790998599/10000000000) (imul_nn (1240025331/2000000000) (6216829731/10000000000) pt12.2 hd2.1 (by norm_num)) (imul_nx (-143542217/2500000000) (143542217/2500000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4144204647/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7355925639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5625957787/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6790998599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4928318977/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1838980971/5000000000) := imul_px (-4928318977/10000000000) (-1838980971/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1406489111/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1009488253/2500000000) := imul_nn (1406489111/5000000000) (1009488253/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (5071681023/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3161019029/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1406489111/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1009488253/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (880537749366743167/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (179073803053046837/12800000000000000) := imul_nn (880537749366743167/64000000000000000) (179073803053046837/12800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (624967/524288) (746681/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2679/2048) (60857/524288) (by norm_num) hx3
  have hc3r : (291674243/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1858867741/5000000000) := cos_encl2 _ (2679/2048) (isub (291674243/2000000000) (1858867741/5000000000) (imul_nn (1289653167/5000000000) (2596800363/10000000000) pt13.1 hd3.1 (by norm_num)) (imul_px (-1120935119/10000000000) (1120935119/10000000000) pt13.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4645232813/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9958372073/10000000000) := sin_encl2 _ (2679/2048) (iadd (4645232813/5000000000) (9958372073/10000000000) (imul_nn (1198986321/1250000000) (9656947131/10000000000) pt13.2 hd3.1 (by norm_num)) (imul_px (-150712471/5000000000) (150712471/5000000000) pt13.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (291674243/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1858867741/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4645232813/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9958372073/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (97224707/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (25483421/156250000) := imul_nn (97224707/2000000000) (25483421/156250000) hp3 hc3 (by norm_num)
  have hi3 : (3096820583/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4368653151/10000000000) := imul_nn (3096820583/10000000000) (4368653151/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2778902279/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3976488501/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1181959761/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8406606163/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1111114930436844837/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11298299043134357/640000000000000) := imul_nn (1111114930436844837/64000000000000000) (11298299043134357/640000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (2513757/524288) (2667171/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (10119/2048) (76707/524288) (by norm_num) hx4
  have hc4r : (816172093/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3690481149/10000000000) := cos_encl2 _ (10119/2048) (isub (816172093/10000000000) (3690481149/10000000000) (imul_nn (1120601607/5000000000) (566362507/2500000000) pt14.1 hd4.1 (by norm_num)) (imul_nx (-1425031121/10000000000) (1425031121/10000000000) pt14.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1007145817/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4652154901/5000000000) := sin_encl2 _ (10119/2048) (iadd (-1007145817/1000000000) (-4652154901/5000000000) (imul_py (-9740006991/10000000000) (-9635760981/10000000000) pt14.2 hd4.1 (by norm_num)) (imul_px (-331451179/10000000000) (331451179/10000000000) pt14.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (816172093/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3690481149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1007145817/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4652154901/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (8161717/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1304782651/10000000000) := imul_nn (8161717/400000000) (1304782651/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-28486397/80000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2326076341/10000000000) := imul_px (-28486397/80000000) (-2326076341/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5761847483/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9257759653/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (117449959/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3040264911/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2579928973630366701/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (26233837972690337/1280000000000000) := imul_nn (2579928973630366701/128000000000000000) (26233837972690337/1280000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (85599/65536) (107873/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3023/2048) (11137/65536) (by norm_num) hx5
  have hc5r : (-759604941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1318779341/5000000000) := cos_encl2 _ (3023/2048) (isub (-759604941/10000000000) (1318779341/5000000000) (imul_nn (728241/7812500) (945805261/10000000000) pt15.1 hd5.1 (by norm_num)) (imul_px (-1691753421/10000000000) (1691753421/10000000000) pt15.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9650698843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (505794979/500000000) := sin_encl2 _ (3023/2048) (iadd (9650698843/10000000000) (505794979/500000000) (imul_nn (9811426279/10000000000) (622198259/625000000) pt15.2 hd5.1 (by norm_num)) (imul_px (-40181859/2500000000) (40181859/2500000000) pt15.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-759604941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1318779341/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9650698843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (505794979/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2839687/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (788814363/10000000000) := imul_px (-2839687/125000000) (788814363/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1930138503/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3025360889/10000000000) := imul_nn (1930138503/10000000000) (3025360889/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5534672523/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (156977719/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4279137683/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9105890711/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-156977719/625000000) (0) hM hS5 (by norm_num)
  have e2 := imul_nn (26794756663/5000000000) (115957827023/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-2839687/25000000) (788814363/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (24970997511/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (59950949419/5000000000) := iadd (24970997511/5000000000) (59950949419/5000000000) (iadd (25538934911/5000000000) (115957827023/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4332070339/625000000) (25587368197/2000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1138236339/5000000000) (0) hM hI5 (by norm_num)
  have f3 := icmul (1930138503/2000000000) (3025360889/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (54186320979/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (30140655287/2500000000) := isub (54186320979/10000000000) (30140655287/2500000000) (isub (4332070339/625000000) (130213313663/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-197203591/10000000000) (2839687/500000000) hM hr5 (by norm_num)
  have u2 := imul_nn (6042992227/2500000000) (38526080071/10000000000) hT hi5 (by norm_num)
  have hY := iadd (23974765317/10000000000) (38582873811/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-723232783/2500000000) (627816119/625000000) hT hr5 (by norm_num)
  have v2 := imul_py (-756340223/10000000000) (0) hM hi5 (by norm_num)
  have hYI := isub (-723232783/2500000000) (10801398127/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1624143066407/10000000000) (-392091217041/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1603/256) (815/64) hT h2s (by norm_num)
  have g1 := imul_nx (-25622947567/2000000000) (7379292723/2000000000) hw hr5 (by norm_num)
  have g2 := imul_nn (6042992227/5000000000) (38526080071/10000000000) hwi hi5 (by norm_num)
  have hZ := iadd (-116028753381/10000000000) (37711271843/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-723232783/2500000000) (627816119/625000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-3930895129/80000000) (-302716141879/10000000000) hw hi5 (by norm_num)
  have hZI := isub (299823210747/10000000000) (501406949029/10000000000) g3 g4 (by norm_num)
  have hPR2 : (28716745559/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (4366862343/400000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (53782675427/10000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (65182934599/5000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28716745559/10000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (53782675427/10000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (3/4) (1) (815/64) (627195/2097152) (28716745559/10000000000) (53782675427/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (815/64) ≤ t) (h4 : t ≤ (3287/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (815/64) ≤ t ∧ t ≤ (3287/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp17 rp18 h1 h2
  have hx2r : (56491495215559641/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1139187391251730679/128000000000000000) := imul_nn (56491495215559641/6400000000000000) (1139187391251730679/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (666747/262144) (685957/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1321/512) (9605/262144) (by norm_num) hx2
  have hc2r : (-4329796941/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330548687/400000000) := cos_encl2 _ (1321/512) (isub (-4329796941/5000000000) (-330548687/400000000) (imul_py (-846449643/1000000000) (-8458814627/10000000000) pt16.1 hd2.1 (by norm_num)) (imul_px (-48774363/2500000000) (48774363/2500000000) pt16.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1252743259/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (5634828369/10000000000) := sin_encl2 _ (1321/512) (iadd (1252743259/2500000000) (5634828369/10000000000) (imul_nn (5321113601/10000000000) (1331171951/2500000000) pt16.2 hd2.1 (by norm_num)) (imul_nx (-62028113/2000000000) (62028113/2000000000) pt16.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4329796941/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-330548687/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1252743259/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5634828369/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6123259/10000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-223823639/400000000) := imul_px (-6123259/10000000) (-223823639/400000000) hp2 hc2 (by norm_num)
  have hi2 : (212066759/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (398442629/1000000000) := imul_nn (212066759/625000000) (398442629/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3876741/10000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (176176361/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (212066759/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (398442629/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3r : (89536901526375007/6400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3611138592854999713/256000000000000000) := imul_nn (89536901526375007/6400000000000000) (3611138592854999713/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1492929/1048576) (1614911/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3035/2048) (60991/1048576) (by norm_num) hx3
  have hc3r : (76649141/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (73340937/500000000) := cos_encl2 _ (3035/2048) (isub (76649141/2500000000) (73340937/500000000) (imul_nn (110744629/1250000000) (27733071/312500000) pt19.1 hd3.1 (by norm_num)) (imul_px (-144840117/2500000000) (144840117/2500000000) pt19.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4946037069/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2503040637/2500000000) := sin_encl2 _ (3035/2048) (iadd (4946037069/5000000000) (2503040637/2500000000) (imul_nn (9943693637/10000000000) (9960543049/10000000000) pt19.2 hd3.1 (by norm_num)) (imul_px (-51619499/10000000000) (51619499/10000000000) pt19.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (76649141/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (73340937/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4946037069/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2503040637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (82633563/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (423434221/5000000000) := imul_nn (82633563/5000000000) (423434221/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (213288061/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5780526429/10000000000) := imul_nn (213288061/400000000) (5780526429/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2021004063/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5251277467/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8725269669/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9764952719/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp23 rp24 h1 h2
  have hx4r : (112982990431195077/6400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (227837478250200193/12800000000000000) := imul_nn (112982990431195077/6400000000000000) (227837478250200193/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5333977/1048576) (5487655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1321/256) (76839/1048576) (by norm_num) hx4
  have hc4r : (1828681677/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2495046019/5000000000) := cos_encl2 _ (1321/256) (isub (1828681677/5000000000) (2495046019/5000000000) (imul_nn (4317915431/10000000000) (4329539961/10000000000) pt22.1 hd4.1 (by norm_num)) (imul_nx (-660552077/10000000000) (660552077/10000000000) pt22.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2332856547/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8672691747/10000000000) := sin_encl2 _ (1321/256) (iadd (-2332856547/2500000000) (-8672691747/10000000000) (imul_py (-450708009/500000000) (-1797991551/2000000000) pt22.2 hd4.1 (by norm_num)) (imul_px (-39658251/1250000000) (39658251/1250000000) pt22.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1828681677/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2495046019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2332856547/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8672691747/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (419226989/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1247523307/5000000000) := imul_nn (419226989/2500000000) (1247523307/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4665714207/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-397644543/1000000000) := imul_px (-4665714207/10000000000) (-397644543/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2859458041/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7746324081/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2029777731/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5788507289/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp26 rp27 h1 h2
  have hx5r : (262338379726606221/12800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (529022241817381213/25600000000000000) := imul_nn (262338379726606221/12800000000000000) (529022241817381213/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (431373/262144) (475891/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (443/256) (22259/262144) (by norm_num) hx5
  have hc5r : (-2428260303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-745904091/10000000000) := cos_encl2 _ (443/256) (isub (-2428260303/10000000000) (-745904091/10000000000) (imul_py (-794974027/5000000000) (-79210817/500000000) pt25.1 hd5.1 (by norm_num)) (imul_px (-838312249/10000000000) (838312249/10000000000) pt25.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9702198451/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (400311953/400000000) := sin_encl2 _ (443/256) (iadd (9702198451/10000000000) (400311953/400000000) (imul_nn (4918601541/5000000000) (4936397097/5000000000) pt25.2 hd5.1 (by norm_num)) (imul_nx (-135004631/10000000000) (135004631/10000000000) pt25.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2428260303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-745904091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9702198451/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (400311953/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1085951443/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-60331229/2000000000) := imul_px (-1085951443/10000000000) (-60331229/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (1961866023/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (559453179/1250000000) := imul_nn (1961866023/5000000000) (559453179/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (4632964639/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (232645873/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1995821877/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10264132721/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6r : (292056793484020723/12800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1177902675071108443/51200000000000000) := imul_nn (292056793484020723/12800000000000000) (1177902675071108443/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2080049/524288) (2179279/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (8319/2048) (49615/524288) (by norm_num) hx6
  have hc6r : (-6808009629/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5274612311/10000000000) := cos_encl2 _ (8319/2048) (isub (-6808009629/10000000000) (-5274612311/10000000000) (imul_py (-3027433473/5000000000) (-3013877497/5000000000) pt28.1 hd6.1 (by norm_num)) (imul_nx (-753142683/10000000000) (753142683/10000000000) pt28.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8531545127/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7349927323/10000000000) := sin_encl2 _ (8319/2048) (iadd (-8531545127/10000000000) (-7349927323/10000000000) (imul_py (-7958554283/10000000000) (-7922918167/10000000000) pt28.2 hd6.1 (by norm_num)) (imul_nx (-143247711/2500000000) (143247711/2500000000) pt28.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-6808009629/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5274612311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8531545127/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7349927323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1389679603/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-192521971/1000000000) := imul_px (-1389679603/5000000000) (-192521971/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3482989857/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2682704267/10000000000) := imul_px (-3482989857/10000000000) (-2682704267/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1853605433/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2759724113/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4500297651/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3790714227/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp32 rp33 h1 h2
  have hx7r : (317183354295863777/12800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1599051664986935637/64000000000000000) := imul_nn (317183354295863777/12800000000000000) (1599051664986935637/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 3 (3109233/524288) (3217039/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3089/512) (53903/524288) (by norm_num) hx7
  have hc7r : (9383616991/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971755523/5000000000) := cos_encl2 _ (3089/512) (isub (9383616991/10000000000) (4971755523/5000000000) (imul_nn (9637959739/10000000000) (4844584149/5000000000) pt31.1 hd7.1 (by norm_num)) (imul_nx (-63585687/2500000000) (63585687/2500000000) pt31.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3470027917/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-146463127/1000000000) := sin_encl2 _ (3089/512) (iadd (-3470027917/10000000000) (-146463127/1000000000) (imul_py (-1236933477/5000000000) (-2460792233/10000000000) pt31.2 hd7.1 (by norm_num)) (imul_px (-996160963/10000000000) (996160963/10000000000) pt31.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9383616991/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4971755523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3470027917/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-146463127/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (785131617/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3758295333/10000000000) := imul_nn (785131617/2500000000) (3758295333/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1311547769/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-49018553/1000000000) := imul_px (-1311547769/10000000000) (-49018553/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (4994131901/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9277743559/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1594374941/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1772810731/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-231943589/500000000) (-1092466353/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (20303368389/5000000000) (45525225569/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (5495921319/2500000000) (26308067331/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (28975775137/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (115173585763/10000000000) := iadd (28975775137/5000000000) (115173585763/10000000000) (iadd (17983932499/5000000000) (2777047451/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31798574213/5000000000) (119124777651/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1772810731/5000000000) (-1395078073/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (-9180834383/10000000000) (-343129871/1000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (68423525209/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (16481404187/1250000000) := isub (68423525209/10000000000) (16481404187/1250000000) (isub (64992226499/10000000000) (122670399113/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1879147667/10000000000) (-1373980329/10000000000) hM hr7 (by norm_num)
  have u2 := imul_px (-673602737/400000000) (-3121103179/5000000000) hT hi7 (by norm_num)
  have hY := iadd (-4679804023/2500000000) (-7616186687/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1999632087/500000000) (48255924843/10000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (214456169/10000000000) (131154777/2000000000) hM hi7 (by norm_num)
  have hYI := isub (7867373571/2000000000) (24020734337/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-330285675049/2000000000) (-811915283203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1003112793/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-620655555547/10000000000) (-254984143667/5000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-1052504277/5000000000) (0) hwi hi7 (by norm_num)
  have hZ := iadd (-622760564101/10000000000) (-254984143667/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (3015995303/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (39798912341/5000000000) (108296360061/5000000000) hw hi7 (by norm_num)
  have hZI := isub (-108296360061/5000000000) (-18391458519/2500000000) g3 g4 (by norm_num)
  have hPR2 : (54345827377/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (11846214277/1000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10456076527/2500000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (11130701583/1000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (54345827377/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10456076527/2500000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (9/16) (3287/256) (3170597/8388608) (54345827377/10000000000) (10456076527/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (815/64) ≤ t) (h4 : t ≤ (3287/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (815/64) ≤ t ∧ t ≤ (3287/256) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (56491495215559641/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1139187391251730679/128000000000000000) := imul_nn (56491495215559641/6400000000000000) (1139187391251730679/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (666747/262144) (685957/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1321/512) (9605/262144) (by norm_num) hx2
  have hc2r : (-4329796941/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330548687/400000000) := cos_encl2 _ (1321/512) (isub (-4329796941/5000000000) (-330548687/400000000) (imul_py (-846449643/1000000000) (-8458814627/10000000000) pt16.1 hd2.1 (by norm_num)) (imul_px (-48774363/2500000000) (48774363/2500000000) pt16.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1252743259/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (5634828369/10000000000) := sin_encl2 _ (1321/512) (iadd (1252743259/2500000000) (5634828369/10000000000) (imul_nn (5321113601/10000000000) (1331171951/2500000000) pt16.2 hd2.1 (by norm_num)) (imul_nx (-62028113/2000000000) (62028113/2000000000) pt16.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4329796941/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-330548687/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1252743259/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5634828369/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5863652601/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2679178169/5000000000) := imul_px (-5863652601/10000000000) (-2679178169/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (406151653/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (119234359/312500000) := imul_nn (406151653/1250000000) (119234359/312500000) hp2 hs2 (by norm_num)
  have hS2 : (4136347399/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2320821831/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (406151653/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (119234359/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3r : (89536901526375007/6400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3611138592854999713/256000000000000000) := imul_nn (89536901526375007/6400000000000000) (3611138592854999713/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1492929/1048576) (1614911/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3035/2048) (60991/1048576) (by norm_num) hx3
  have hc3r : (76649141/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (73340937/500000000) := cos_encl2 _ (3035/2048) (isub (76649141/2500000000) (73340937/500000000) (imul_nn (110744629/1250000000) (27733071/312500000) pt19.1 hd3.1 (by norm_num)) (imul_px (-144840117/2500000000) (144840117/2500000000) pt19.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4946037069/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2503040637/2500000000) := sin_encl2 _ (3035/2048) (iadd (4946037069/5000000000) (2503040637/2500000000) (imul_nn (9943693637/10000000000) (9960543049/10000000000) pt19.2 hd3.1 (by norm_num)) (imul_px (-51619499/10000000000) (51619499/10000000000) pt19.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (76649141/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (73340937/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4946037069/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2503040637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (154300149/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (197667783/2500000000) := imul_nn (154300149/10000000000) (197667783/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4978361453/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2698468349/5000000000) := imul_nn (4978361453/10000000000) (2698468349/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1072661887/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2716157397/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8227574677/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4606218093/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4r : (112982990431195077/6400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (227837478250200193/12800000000000000) := imul_nn (112982990431195077/6400000000000000) (227837478250200193/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5333977/1048576) (5487655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1321/256) (76839/1048576) (by norm_num) hx4
  have hc4r : (1828681677/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2495046019/5000000000) := cos_encl2 _ (1321/256) (isub (1828681677/5000000000) (2495046019/5000000000) (imul_nn (4317915431/10000000000) (4329539961/10000000000) pt22.1 hd4.1 (by norm_num)) (imul_nx (-660552077/10000000000) (660552077/10000000000) pt22.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2332856547/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8672691747/10000000000) := sin_encl2 _ (1321/256) (iadd (-2332856547/2500000000) (-8672691747/10000000000) (imul_py (-450708009/500000000) (-1797991551/2000000000) pt22.2 hd4.1 (by norm_num)) (imul_px (-39658251/1250000000) (39658251/1250000000) pt22.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1828681677/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2495046019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2332856547/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8672691747/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (96108209/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1143984023/5000000000) := imul_nn (96108209/625000000) (1143984023/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4278479189/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3646416461/10000000000) := imul_px (-4278479189/10000000000) (-3646416461/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1457094723/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (193007071/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (61704617/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (222640789/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (262338379726606221/12800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (529022241817381213/25600000000000000) := imul_nn (262338379726606221/12800000000000000) (529022241817381213/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (431373/262144) (475891/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (443/256) (22259/262144) (by norm_num) hx5
  have hc5r : (-2428260303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-745904091/10000000000) := cos_encl2 _ (443/256) (isub (-2428260303/10000000000) (-745904091/10000000000) (imul_py (-794974027/5000000000) (-79210817/500000000) pt25.1 hd5.1 (by norm_num)) (imul_px (-838312249/10000000000) (838312249/10000000000) pt25.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9702198451/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (400311953/400000000) := sin_encl2 _ (443/256) (iadd (9702198451/10000000000) (400311953/400000000) (imul_nn (4918601541/5000000000) (4936397097/5000000000) pt25.2 hd5.1 (by norm_num)) (imul_nx (-135004631/10000000000) (135004631/10000000000) pt25.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2428260303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-745904091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9702198451/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (400311953/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-30688437/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-272788823/10000000000) := imul_px (-30688437/312500000) (-272788823/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (221765383/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2023662477/5000000000) := imul_nn (221765383/625000000) (2023662477/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1211587227/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7447494017/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (468583851/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9613344679/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp42 rp43 h1 h2
  have hx6r : (292056793484020723/12800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1177902675071108443/51200000000000000) := imul_nn (292056793484020723/12800000000000000) (1177902675071108443/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2080049/524288) (2179279/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (8319/2048) (49615/524288) (by norm_num) hx6
  have hc6r : (-6808009629/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5274612311/10000000000) := cos_encl2 _ (8319/2048) (isub (-6808009629/10000000000) (-5274612311/10000000000) (imul_py (-3027433473/5000000000) (-3013877497/5000000000) pt28.1 hd6.1 (by norm_num)) (imul_nx (-753142683/10000000000) (753142683/10000000000) pt28.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8531545127/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7349927323/10000000000) := sin_encl2 _ (8319/2048) (iadd (-8531545127/10000000000) (-7349927323/10000000000) (imul_py (-7958554283/10000000000) (-7922918167/10000000000) pt28.2 hd6.1 (by norm_num)) (imul_nx (-143247711/2500000000) (143247711/2500000000) pt28.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-6808009629/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5274612311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8531545127/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7349927323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1242453877/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1721257351/10000000000) := imul_px (-1242453877/5000000000) (-1721257351/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3113994221/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-239849219/1000000000) := imul_px (-3113994221/10000000000) (-239849219/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1180720577/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2863118333/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (876669479/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7214852489/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1252614271/5000000000) (-55346277/625000000) hM hS6 (by norm_num)
  have e2 := imul_nn (55819189483/10000000000) (92637578639/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-3727361631/2500000000) (-5163772053/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (38404514417/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (81424494101/10000000000) := iadd (38404514417/10000000000) (81424494101/10000000000) (iadd (53313960941/10000000000) (91752038207/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6014295439/2000000000) (73523984067/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-789124491/2500000000) (-1643755273/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (-9341982663/5000000000) (-719547657/500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (5763273201/1250000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (95364447357/10000000000) := isub (5763273201/1250000000) (95364447357/10000000000) (isub (7928808117/2500000000) (76680482031/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (322735753/5000000000) (1087147143/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-39983199237/10000000000) (-15271649491/5000000000) hT hi6 (by norm_num)
  have hY := iadd (-39337727731/10000000000) (-29456151839/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6381165459/2000000000) (-21919136579/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (899434571/10000000000) (170296559/1250000000) hM hi6 (by norm_num)
  have hYI := isub (-33268199767/10000000000) (-456371423/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-330270050049/2000000000) (-811876220703/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (815/512) (3287/1024) hT h2s (by norm_num)
  have g1 := imul_nx (279489582597/10000000000) (410345304141/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-999579981/1000000000) (-954478093/2500000000) hwi hi6 (by norm_num)
  have hZ := iadd (269493782787/10000000000) (406527391769/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-997057103/1250000000) (-342486509/1250000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (9736393873/250000000) (514229513611/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-104441194087/2000000000) (-24512227937/625000000) g3 g4 (by norm_num)
  have hPR2 : (56875559541/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (53369785871/5000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25131305241/5000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (53275692739/5000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (56875559541/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (25131305241/5000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (9/16) (5/8) (3287/256) (6123645/16777216) (56875559541/10000000000) (25131305241/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3287/256) ≤ t) (h4 : t ≤ (1657/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3287/256) ≤ t ∧ t ≤ (1657/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp17 rp18 h1 h2
  have hx2r : (1139187391248739509/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (574272439094650969/64000000000000000) := imul_nn (1139187391248739509/128000000000000000) (574272439094650969/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2743825/1048576) (2820591/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2717/1024) (38383/1048576) (by norm_num) hx2
  have hc2r : (-4501580011/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8653815723/10000000000) := cos_encl2 _ (2717/1024) (isub (-4501580011/5000000000) (-8653815723/10000000000) (imul_py (-353257849/400000000) (-110319119/125000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-171713797/10000000000) (171713797/10000000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (218229567/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1002856441/2000000000) := sin_encl2 _ (2717/1024) (iadd (218229567/500000000) (1002856441/2000000000) (imul_nn (4687865381/10000000000) (1172752041/2500000000) pt44.2 hd2.1 (by norm_num)) (imul_nx (-323274041/10000000000) (323274041/10000000000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4501580011/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8653815723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (218229567/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1002856441/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1273239401/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1464934367/2500000000) := imul_px (-1273239401/2000000000) (-1464934367/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2955385257/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1772816893/5000000000) := imul_nn (2955385257/10000000000) (1772816893/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (726760599/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1035065633/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2955385257/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1772816893/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3r : (1805569296424507043/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1820400562324531343/128000000000000000) := imul_nn (1805569296424507043/128000000000000000) (1820400562324531343/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1614427/1048576) (1736101/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (409/256) (60837/1048576) (by norm_num) hx3
  have hc3r : (-106068063/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (77965663/2500000000) := cos_encl2 _ (409/256) (isub (-106068063/1250000000) (77965663/2500000000) (imul_py (-268566937/10000000000) (-53622983/2000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-579977567/10000000000) (579977567/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (996398627/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10011974841/10000000000) := sin_encl2 _ (409/256) (iadd (996398627/1000000000) (10011974841/10000000000) (imul_nn (9979568171/10000000000) (499819647/500000000) pt45.2 hd3.1 (by norm_num)) (imul_nx (-15581901/10000000000) (15581901/10000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-106068063/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (77965663/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (996398627/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (10011974841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-489907541/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (180054039/10000000000) := imul_px (-489907541/10000000000) (180054039/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (67137061/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5780418057/10000000000) := imul_nn (67137061/125000000) (5780418057/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1571947727/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4320316571/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8326350137/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9326051843/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp23 rp24 h1 h2
  have hx4r : (2278374782499007473/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (114854487818856623/6400000000000000) := imul_nn (2278374782499007473/128000000000000000) (114854487818856623/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (2743825/524288) (2820591/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2717/512) (38383/524288) (by norm_num) hx4
  have hc4r : (62216149/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6205480949/10000000000) := cos_encl2 _ (2717/512) (isub (62216149/125000000) (6205480949/10000000000) (imul_nn (2791942193/5000000000) (5598888483/10000000000) pt46.1 hd4.1 (by norm_num)) (imul_nx (-303296233/5000000000) (303296233/5000000000) pt46.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2173892641/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7853579723/10000000000) := sin_encl2 _ (2717/512) (iadd (-2173892641/2500000000) (-7853579723/10000000000) (imul_py (-8285677267/10000000000) (-413173651/500000000) pt46.2 hd4.1 (by norm_num)) (imul_px (-409893297/10000000000) (409893297/10000000000) pt46.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (62216149/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6205480949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2173892641/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7853579723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2282097679/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (620548243/2000000000) := imul_nn (2282097679/10000000000) (620548243/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4347786319/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3600881031/10000000000) := imul_px (-4347786319/10000000000) (-3600881031/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5425993133/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3711528893/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1989281909/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1431292703/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp26 rp27 h1 h2
  have hx5r : (5290222418167819929/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (266683862090477843/12800000000000000) := imul_nn (5290222418167819929/256000000000000000) (266683862090477843/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (475889/262144) (520463/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (973/512) (22287/262144) (by norm_num) hx5
  have hc5r : (-505126423/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-605118811/2500000000) := cos_encl2 _ (973/512) (isub (-505126423/1250000000) (-605118811/2500000000) (imul_py (-3236591907/10000000000) (-3224894721/10000000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-804419477/10000000000) (804419477/10000000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9152373091/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434226597/2500000000) := sin_encl2 _ (973/512) (iadd (9152373091/10000000000) (2434226597/2500000000) (imul_nn (9427542173/10000000000) (4730868653/5000000000) pt47.2 hd5.1 (by norm_num)) (imul_nx (-137584541/5000000000) (137584541/5000000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-505126423/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-605118811/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9152373091/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2434226597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-451798983/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-978880851/10000000000) := imul_px (-451798983/2500000000) (-978880851/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3701373433/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1088619651/2500000000) := imul_nn (3701373433/10000000000) (1088619651/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (3618797201/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1288835387/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7679937251/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1259956177/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6r : (5889513375349546727/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (593789088102472373/25600000000000000) := imul_nn (5889513375349546727/256000000000000000) (593789088102472373/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1089563/262144) (1139173/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4353/1024) (24805/262144) (by norm_num) hx6
  have hc6r : (-2649707647/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44811483/125000000) := cos_encl2 _ (4353/1024) (isub (-2649707647/5000000000) (-44811483/125000000) (imul_py (-4452132643/10000000000) (-4432201291/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-847282651/10000000000) (847282651/10000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-18311567/19531250) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4246441259/5000000000) := sin_encl2 _ (4353/1024) (iadd (-18311567/19531250) (-4246441259/5000000000) (imul_py (-4477122819/5000000000) (-557134949/625000000) pt48.2 hd6.1 (by norm_num)) (imul_nx (-210638333/5000000000) (210638333/5000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2649707647/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-44811483/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-18311567/19531250) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4246441259/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-432695589/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-261697187/2000000000) := imul_px (-432695589/2000000000) (-261697187/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-382754221/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1549939963/5000000000) := imul_px (-382754221/1000000000) (-1549939963/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (181914907/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5135691/10000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3852395041/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (697976949/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp32 rp33 h1 h2
  have hx7r : (6396206659941743773/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (806093279246532507/32000000000000000) := imul_nn (6396206659941743773/256000000000000000) (806093279246532507/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 3 (1608417/262144) (1662239/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1597/256) (26911/262144) (by norm_num) hx7
  have hc7r : (9891198501/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5018000817/5000000000) := cos_encl2 _ (1597/256) (isub (9891198501/10000000000) (5018000817/5000000000) (imul_nn (1242160039/1250000000) (9989919823/10000000000) pt49.1 hd7.1 (by norm_num)) (imul_nx (-46081811/10000000000) (46081811/10000000000) pt49.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-73721403/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (115802803/2000000000) := sin_encl2 _ (1597/256) (iadd (-73721403/500000000) (115802803/2000000000) (imul_py (-224444841/5000000000) (-446524363/10000000000) pt49.2 hd7.1 (by norm_num)) (imul_px (-512769189/5000000000) (512769189/5000000000) pt49.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9891198501/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5018000817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-73721403/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (115802803/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (827601199/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1896626751/5000000000) := imul_nn (827601199/2500000000) (1896626751/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-139320409/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (21884681/1000000000) := imul_px (-139320409/2500000000) (21884681/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1191431013/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4464472251/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (659022681/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (71986163/100000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8r : (6835124347498547587/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3445634634564964639/128000000000000000) := imul_nn (6835124347498547587/256000000000000000) (3445634634564964639/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1643077/1048576) (1873339/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1717/1024) (115131/1048576) (by norm_num) hx8
  have hc8r : (-2149449709/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (40558637/10000000000) := cos_encl2 _ (1717/1024) (isub (-2149449709/10000000000) (40558637/10000000000) (imul_py (-1057633107/10000000000) (-210251593/2000000000) pt50.1 hd8.1 (by norm_num)) (imul_px (-545908301/5000000000) (545908301/5000000000) pt50.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9767848521/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10060038773/10000000000) := sin_encl2 _ (1717/1024) (iadd (9767848521/10000000000) (10060038773/10000000000) (imul_nn (9883973969/10000000000) (397756533/400000000) pt50.2 hd8.1 (by norm_num)) (imul_nx (-14515681/1250000000) (14515681/1250000000) pt50.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2149449709/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (40558637/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9767848521/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (10060038773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-37997277/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (286793/200000000) := imul_px (-37997277/500000000) (286793/200000000) hp8 hc8 (by norm_num)
  have hi8 : (1516284237/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (222297641/625000000) := imul_nn (1516284237/5000000000) (222297641/625000000) hp8 hs8 (by norm_num)
  have hS8 : (250361157/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1117910519/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6327681879/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2688844639/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1117910519/2500000000) (-1752528099/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (40623223313/5000000000) (8701983529/625000000) hT hI8 (by norm_num)
  have e3 := icmul (-37997277/62500000) (286793/25000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7069524023/1000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (27518785113/2000000000) := iadd (7069524023/1000000000) (27518785113/2000000000) (iadd (1535496091/200000000) (27495841673/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (51433570191/10000000000) (28943402031/2500000000) hT hS8 (by norm_num)
  have f2 := imul_py (-2688844639/5000000000) (-1384180411/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (1516284237/625000000) (222297641/78125000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (5149566593/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (9689074961/1000000000) := isub (5149566593/2000000000) (9689074961/1000000000) (isub (54201931013/10000000000) (60575648701/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-286793/400000000) (37997277/1000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (38937705367/10000000000) (46043398893/10000000000) hT hi8 (by norm_num)
  have hY := iadd (19465267771/5000000000) (46423371663/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9837732499/10000000000) (185631251/10000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-222297641/1250000000) (-1326748707/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-531936487/625000000) (1964012379/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1678623657227/10000000000) (-412700843811/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1657/1024) hT h2s (by norm_num)
  have g1 := imul_nx (-2407087573/10000000000) (25513251233/2000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (0) (2877712431/5000000000) hwi hi8 (by norm_num)
  have hZ := iadd (-2407087573/10000000000) (133321681027/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1229716563/10000000000) (23203907/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-298523263303/5000000000) (-500617427253/10000000000) hw hi8 (by norm_num)
  have hZI := isub (49938771069/1000000000) (597069730513/10000000000) g3 g4 (by norm_num)
  have hPR2 : (47458480569/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (23903485061/2000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14983891047/5000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (53682858933/5000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (47458480569/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14983891047/5000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (1/2) (9/16) (1657/128) (1482911/4194304) (47458480569/10000000000) (14983891047/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3287/256) ≤ t) (h4 : t ≤ (1657/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3287/256) ≤ t ∧ t ≤ (1657/128) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (1139187391248739509/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (574272439094650969/64000000000000000) := imul_nn (1139187391248739509/128000000000000000) (574272439094650969/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2743825/1048576) (2820591/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2717/1024) (38383/1048576) (by norm_num) hx2
  have hc2r : (-4501580011/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8653815723/10000000000) := cos_encl2 _ (2717/1024) (isub (-4501580011/5000000000) (-8653815723/10000000000) (imul_py (-353257849/400000000) (-110319119/125000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-171713797/10000000000) (171713797/10000000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (218229567/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1002856441/2000000000) := sin_encl2 _ (2717/1024) (iadd (218229567/500000000) (1002856441/2000000000) (imul_nn (4687865381/10000000000) (1172752041/2500000000) pt44.2 hd2.1 (by norm_num)) (imul_nx (-323274041/10000000000) (323274041/10000000000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4501580011/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8653815723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (218229567/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1002856441/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6096290819/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-561130389/1000000000) := imul_px (-6096290819/10000000000) (-561130389/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (707521663/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3395310369/10000000000) := imul_nn (707521663/2500000000) (3395310369/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3903709181/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (438869611/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (707521663/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3395310369/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3r : (1805569296424507043/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1820400562324531343/128000000000000000) := imul_nn (1805569296424507043/128000000000000000) (1820400562324531343/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1614427/1048576) (1736101/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (409/256) (60837/1048576) (by norm_num) hx3
  have hc3r : (-106068063/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (77965663/2500000000) := cos_encl2 _ (409/256) (isub (-106068063/1250000000) (77965663/2500000000) (imul_py (-268566937/10000000000) (-53622983/2000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-579977567/10000000000) (579977567/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (996398627/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10011974841/10000000000) := sin_encl2 _ (409/256) (iadd (996398627/1000000000) (10011974841/10000000000) (imul_nn (9979568171/10000000000) (499819647/500000000) pt45.2 hd3.1 (by norm_num)) (imul_nx (-15581901/10000000000) (15581901/10000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-106068063/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (77965663/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (996398627/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (10011974841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-228698893/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2101323/125000000) := imul_px (-228698893/5000000000) (2101323/125000000) hp3 hc3 (by norm_num)
  have hi3 : (5014552507/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5396835517/10000000000) := imul_nn (5014552507/10000000000) (5396835517/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (689262279/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (91136039/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7844639159/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4396072943/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4r : (2278374782499007473/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (114854487818856623/6400000000000000) := imul_nn (2278374782499007473/128000000000000000) (114854487818856623/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (2743825/524288) (2820591/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2717/512) (38383/524288) (by norm_num) hx4
  have hc4r : (62216149/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6205480949/10000000000) := cos_encl2 _ (2717/512) (isub (62216149/125000000) (6205480949/10000000000) (imul_nn (2791942193/5000000000) (5598888483/10000000000) pt46.1 hd4.1 (by norm_num)) (imul_nx (-303296233/5000000000) (303296233/5000000000) pt46.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2173892641/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7853579723/10000000000) := sin_encl2 _ (2717/512) (iadd (-2173892641/2500000000) (-7853579723/10000000000) (imul_py (-8285677267/10000000000) (-413173651/500000000) pt46.2 hd4.1 (by norm_num)) (imul_px (-409893297/10000000000) (409893297/10000000000) pt46.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (62216149/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6205480949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2173892641/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7853579723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (418538551/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2845226503/10000000000) := imul_nn (418538551/2000000000) (2845226503/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3986938003/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-825505599/2500000000) := imul_px (-3986938003/10000000000) (-825505599/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (110780083/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7402028453/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (964425289/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (549012349/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (5290222418167819929/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (266683862090477843/12800000000000000) := imul_nn (5290222418167819929/256000000000000000) (266683862090477843/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (475889/262144) (520463/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (973/512) (22287/262144) (by norm_num) hx5
  have hc5r : (-505126423/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-605118811/2500000000) := cos_encl2 _ (973/512) (isub (-505126423/1250000000) (-605118811/2500000000) (imul_py (-3236591907/10000000000) (-3224894721/10000000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-804419477/10000000000) (804419477/10000000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9152373091/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434226597/2500000000) := sin_encl2 _ (973/512) (iadd (9152373091/10000000000) (2434226597/2500000000) (imul_nn (9427542173/10000000000) (4730868653/5000000000) pt47.2 hd5.1 (by norm_num)) (imul_nx (-137584541/5000000000) (137584541/5000000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-505126423/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-605118811/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9152373091/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2434226597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-102140881/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-177041151/2000000000) := imul_px (-102140881/625000000) (-177041151/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3347166371/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3937771421/10000000000) := imul_nn (3347166371/10000000000) (3937771421/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1952375027/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3258411349/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7204867527/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9427894911/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp42 rp43 h1 h2
  have hx6r : (5889513375349546727/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (593789088102472373/25600000000000000) := imul_nn (5889513375349546727/256000000000000000) (593789088102472373/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1089563/262144) (1139173/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4353/1024) (24805/262144) (by norm_num) hx6
  have hc6r : (-2649707647/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44811483/125000000) := cos_encl2 _ (4353/1024) (isub (-2649707647/5000000000) (-44811483/125000000) (imul_py (-4452132643/10000000000) (-4432201291/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-847282651/10000000000) (847282651/10000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-18311567/19531250) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4246441259/5000000000) := sin_encl2 _ (4353/1024) (iadd (-18311567/19531250) (-4246441259/5000000000) (imul_py (-4477122819/5000000000) (-557134949/625000000) pt48.2 hd6.1 (by norm_num)) (imul_nx (-210638333/5000000000) (210638333/5000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2649707647/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-44811483/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-18311567/19531250) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4246441259/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-967137157/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-58493091/500000000) := imul_px (-967137157/5000000000) (-58493091/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-3422043937/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2771471267/10000000000) := imul_px (-3422043937/10000000000) (-2771471267/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (98523787/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2673480439/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (378282359/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1664105911/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp53 rp54 h1 h2
  have hx7r : (6396206659941743773/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (806093279246532507/32000000000000000) := imul_nn (6396206659941743773/256000000000000000) (806093279246532507/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 3 (1608417/262144) (1662239/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1597/256) (26911/262144) (by norm_num) hx7
  have hc7r : (9891198501/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5018000817/5000000000) := cos_encl2 _ (1597/256) (isub (9891198501/10000000000) (5018000817/5000000000) (imul_nn (1242160039/1250000000) (9989919823/10000000000) pt49.1 hd7.1 (by norm_num)) (imul_nx (-46081811/10000000000) (46081811/10000000000) pt49.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-73721403/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (115802803/2000000000) := sin_encl2 _ (1597/256) (iadd (-73721403/500000000) (115802803/2000000000) (imul_py (-224444841/5000000000) (-446524363/10000000000) pt49.2 hd7.1 (by norm_num)) (imul_px (-512769189/5000000000) (512769189/5000000000) pt49.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9891198501/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5018000817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-73721403/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (115802803/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (117252579/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3358870771/10000000000) := imul_nn (117252579/400000000) (3358870771/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-246732389/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (96892833/5000000000) := imul_px (-246732389/5000000000) (96892833/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (980358043/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8705831649/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (822339703/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (685020931/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-3808801347/10000000000) (-183817133/1000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (42234853183/10000000000) (88678100209/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (820768053/400000000) (23512095397/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (58945253161/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (27588006069/2500000000) := iadd (58945253161/10000000000) (27588006069/2500000000) (iadd (9606512959/2500000000) (86839928879/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12587644091/2000000000) (112699711269/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1498483287/5000000000) (-616754777/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (-1727126723/5000000000) (678249831/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (62815230347/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (119150931289/10000000000) := isub (62815230347/10000000000) (119150931289/10000000000) (isub (64171730009/10000000000) (115696677843/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1469505963/10000000000) (-68702683/625000000) hM hr7 (by norm_num)
  have u2 := imul_px (-6388055759/10000000000) (501723201/2000000000) hT hi7 (by norm_num)
  have hY := iadd (-3928780861/5000000000) (1409373077/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (37637619841/10000000000) (21740815889/5000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (-84781229/10000000000) (215890841/10000000000) hM hi7 (by norm_num)
  have hYI := isub (37421729/10000000) (43566413007/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1678545532227/10000000000) (-412681312561/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (16049804687/10000000000) (1657/512) hT h2s (by norm_num)
  have g1 := imul_py (-563801752599/10000000000) (-120969870507/2500000000) hw hr7 (by norm_num)
  have g2 := imul_px (-79850697/500000000) (313577001/5000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-565398766539/10000000000) (-241626164013/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4704702479/10000000000) (2174081589/2000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (-8131951597/2500000000) (82830309843/10000000000) hw hi7 (by norm_num)
  have hZI := isub (-19531401841/2500000000) (43398214333/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2060385157/400000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (6782987577/625000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1253186159/312500000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (50478356099/5000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2060385157/400000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1253186159/312500000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (9/16) (5/8) (1657/128) (5615035/16777216) (2060385157/400000000) (1253186159/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (815/64) ≤ t) (h4 : t ≤ (3287/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (815/64) ≤ t ∧ t ≤ (3287/256) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (56491495215559641/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1139187391251730679/128000000000000000) := imul_nn (56491495215559641/6400000000000000) (1139187391251730679/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (666747/262144) (685957/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1321/512) (9605/262144) (by norm_num) hx2
  have hc2r : (-4329796941/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330548687/400000000) := cos_encl2 _ (1321/512) (isub (-4329796941/5000000000) (-330548687/400000000) (imul_py (-846449643/1000000000) (-8458814627/10000000000) pt16.1 hd2.1 (by norm_num)) (imul_px (-48774363/2500000000) (48774363/2500000000) pt16.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1252743259/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (5634828369/10000000000) := sin_encl2 _ (1321/512) (iadd (1252743259/2500000000) (5634828369/10000000000) (imul_nn (5321113601/10000000000) (1331171951/2500000000) pt16.2 hd2.1 (by norm_num)) (imul_nx (-62028113/2000000000) (62028113/2000000000) pt16.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4329796941/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-330548687/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1252743259/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5634828369/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-701881643/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-614204311/1250000000) := imul_px (-701881643/1250000000) (-614204311/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2979541701/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1826867471/5000000000) := imul_nn (2979541701/10000000000) (1826867471/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (548118357/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (635795689/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2979541701/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1826867471/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (89536901526375007/6400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3611138592854999713/256000000000000000) := imul_nn (89536901526375007/6400000000000000) (3611138592854999713/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1492929/1048576) (1614911/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3035/2048) (60991/1048576) (by norm_num) hx3
  have hc3r : (76649141/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (73340937/500000000) := cos_encl2 _ (3035/2048) (isub (76649141/2500000000) (73340937/500000000) (imul_nn (110744629/1250000000) (27733071/312500000) pt19.1 hd3.1 (by norm_num)) (imul_px (-144840117/2500000000) (144840117/2500000000) pt19.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4946037069/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2503040637/2500000000) := sin_encl2 _ (3035/2048) (iadd (4946037069/5000000000) (2503040637/2500000000) (imul_nn (9943693637/10000000000) (9960543049/10000000000) pt19.2 hd3.1 (by norm_num)) (imul_px (-51619499/10000000000) (51619499/10000000000) pt19.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (76649141/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (73340937/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4946037069/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2503040637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (67250607/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (738202939/10000000000) := imul_nn (67250607/5000000000) (738202939/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2169782931/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (157462533/312500000) := imul_nn (2169782931/5000000000) (157462533/312500000) hp3 hs3 (by norm_num)
  have hS3 : (451944807/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5824568451/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7319107563/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4346267999/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (112982990431195077/6400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (227837478250200193/12800000000000000) := imul_nn (112982990431195077/6400000000000000) (227837478250200193/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5333977/1048576) (5487655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1321/256) (76839/1048576) (by norm_num) hx4
  have hc4r : (1828681677/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2495046019/5000000000) := cos_encl2 _ (1321/256) (isub (1828681677/5000000000) (2495046019/5000000000) (imul_nn (4317915431/10000000000) (4329539961/10000000000) pt22.1 hd4.1 (by norm_num)) (imul_nx (-660552077/10000000000) (660552077/10000000000) pt22.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2332856547/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8672691747/10000000000) := sin_encl2 _ (1321/256) (iadd (-2332856547/2500000000) (-8672691747/10000000000) (imul_py (-450708009/500000000) (-1797991551/2000000000) pt22.2 hd4.1 (by norm_num)) (imul_px (-39658251/1250000000) (39658251/1250000000) pt22.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1828681677/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2495046019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2332856547/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8672691747/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1293072647/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (524519007/2500000000) := imul_nn (1293072647/10000000000) (524519007/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-245211429/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3066258227/10000000000) := imul_px (-245211429/625000000) (-3066258227/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5812520717/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7922644479/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3395724699/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5626277771/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (262338379726606221/12800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (529022241817381213/25600000000000000) := imul_nn (262338379726606221/12800000000000000) (529022241817381213/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (431373/262144) (475891/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (443/256) (22259/262144) (by norm_num) hx5
  have hc5r : (-2428260303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-745904091/10000000000) := cos_encl2 _ (443/256) (isub (-2428260303/10000000000) (-745904091/10000000000) (imul_py (-794974027/5000000000) (-79210817/500000000) pt25.1 hd5.1 (by norm_num)) (imul_px (-838312249/10000000000) (838312249/10000000000) pt25.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9702198451/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (400311953/400000000) := sin_encl2 _ (443/256) (iadd (9702198451/10000000000) (400311953/400000000) (imul_nn (4918601541/5000000000) (4936397097/5000000000) pt25.2 hd5.1 (by norm_num)) (imul_nx (-135004631/10000000000) (135004631/10000000000) pt25.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2428260303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-745904091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9702198451/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (400311953/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-444026799/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-8923089/400000000) := imul_px (-444026799/5000000000) (-8923089/400000000) hp5 hc5 (by norm_num)
  have hi5 : (45338007/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3660011961/10000000000) := imul_nn (45338007/156250000) (3660011961/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4924467119/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3849783627/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6297357147/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2321572433/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6r : (292056793484020723/12800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1177902675071108443/51200000000000000) := imul_nn (292056793484020723/12800000000000000) (1177902675071108443/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2080049/524288) (2179279/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (8319/2048) (49615/524288) (by norm_num) hx6
  have hc6r : (-6808009629/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5274612311/10000000000) := cos_encl2 _ (8319/2048) (isub (-6808009629/10000000000) (-5274612311/10000000000) (imul_py (-3027433473/5000000000) (-3013877497/5000000000) pt28.1 hd6.1 (by norm_num)) (imul_nx (-753142683/10000000000) (753142683/10000000000) pt28.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8531545127/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7349927323/10000000000) := sin_encl2 _ (8319/2048) (iadd (-8531545127/10000000000) (-7349927323/10000000000) (imul_py (-7958554283/10000000000) (-7922918167/10000000000) pt28.2 hd6.1 (by norm_num)) (imul_nx (-143247711/2500000000) (143247711/2500000000) pt28.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-6808009629/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5274612311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8531545127/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7349927323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1110825463/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-21497941/156250000) := imul_px (-1110825463/5000000000) (-21497941/156250000) hp6 hc6 (by norm_num)
  have hi6 : (-2784090529/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-11982553/62500000) := imul_px (-2784090529/10000000000) (-11982553/62500000) hp6 hs6 (by norm_num)
  have hS6 : (2702816193/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (632369903/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1756633309/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1842270313/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2371387137/10000000000) (-42231503/625000000) hM hS6 (by norm_num)
  have e2 := imul_nn (11184813647/2500000000) (94617851857/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-3332476389/2500000000) (-64493823/78125000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (5807592379/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (17137387693/2000000000) := iadd (5807592379/2000000000) (17137387693/2000000000) (iadd (42367867451/10000000000) (93942147809/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34418674957/10000000000) (20298826867/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-276340547/1000000000) (-439158327/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (-8352271587/5000000000) (-35947659/31250000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (46800242491/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6291453507/625000000) := isub (46800242491/10000000000) (6291453507/625000000) (isub (35296991611/10000000000) (41979356469/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (21497941/625000000) (416559549/5000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-35747287379/10000000000) (-24414451737/10000000000) hT hi6 (by norm_num)
  have hY := iadd (-35403320323/10000000000) (-23581332639/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-28525650757/10000000000) (-3504164383/2000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (11982553/250000000) (1044033949/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-14784842353/5000000000) (-3600024807/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-330285675049/2000000000) (-811602783203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (815/256) (3287/512) hT h2s (by norm_num)
  have g1 := imul_nx (223331695983/10000000000) (366889737909/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-1787364369/1000000000) (-3051806467/5000000000) hwi hi6 (by norm_num)
  have hZ := iadd (205458052293/10000000000) (14431444999/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-14262825379/10000000000) (-2190102739/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (311202347669/10000000000) (91954521977/2000000000) hw hi6 (by norm_num)
  have hZI := isub (-1851700919/39062500) (-315582553147/10000000000) g3 g4 (by norm_num)
  have hPR2 : (43682212273/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (10839951703/1000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (24608239509/5000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (2221300149/200000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (43682212273/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (24608239509/5000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (5/8) (3/4) (3287/256) (1368723/4194304) (43682212273/10000000000) (24608239509/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3287/256) ≤ t) (h4 : t ≤ (1657/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3287/256) ≤ t ∧ t ≤ (1657/128) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (1139187391248739509/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (574272439094650969/64000000000000000) := imul_nn (1139187391248739509/128000000000000000) (574272439094650969/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2743825/1048576) (2820591/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2717/1024) (38383/1048576) (by norm_num) hx2
  have hc2r : (-4501580011/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8653815723/10000000000) := cos_encl2 _ (2717/1024) (isub (-4501580011/5000000000) (-8653815723/10000000000) (imul_py (-353257849/400000000) (-110319119/125000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-171713797/10000000000) (171713797/10000000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (218229567/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1002856441/2000000000) := sin_encl2 _ (2717/1024) (iadd (218229567/500000000) (1002856441/2000000000) (imul_nn (4687865381/10000000000) (1172752041/2500000000) pt44.2 hd2.1 (by norm_num)) (imul_nx (-323274041/10000000000) (323274041/10000000000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4501580011/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8653815723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (218229567/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1002856441/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5837828271/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2572794209/5000000000) := imul_px (-5837828271/10000000000) (-2572794209/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1297600467/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (65027209/200000000) := imul_nn (1297600467/5000000000) (65027209/200000000) hp2 hs2 (by norm_num)
  have hS2 : (4162171729/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2427205791/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1297600467/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (65027209/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (1805569296424507043/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1820400562324531343/128000000000000000) := imul_nn (1805569296424507043/128000000000000000) (1820400562324531343/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1614427/1048576) (1736101/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (409/256) (60837/1048576) (by norm_num) hx3
  have hc3r : (-106068063/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (77965663/2500000000) := cos_encl2 _ (409/256) (isub (-106068063/1250000000) (77965663/2500000000) (imul_py (-268566937/10000000000) (-53622983/2000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-579977567/10000000000) (579977567/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (996398627/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10011974841/10000000000) := sin_encl2 _ (409/256) (iadd (996398627/1000000000) (10011974841/10000000000) (imul_nn (9979568171/10000000000) (499819647/500000000) pt45.2 hd3.1 (by norm_num)) (imul_nx (-15581901/10000000000) (15581901/10000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-106068063/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (77965663/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (996398627/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (10011974841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-427045299/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (31390099/2000000000) := imul_px (-427045299/10000000000) (31390099/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4371113081/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5038706589/10000000000) := imul_nn (4371113081/10000000000) (5038706589/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (373512643/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5011362077/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1393262803/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8290067039/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (2278374782499007473/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (114854487818856623/6400000000000000) := imul_nn (2278374782499007473/128000000000000000) (114854487818856623/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (2743825/524288) (2820591/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2717/512) (38383/524288) (by norm_num) hx4
  have hc4r : (62216149/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6205480949/10000000000) := cos_encl2 _ (2717/512) (isub (62216149/125000000) (6205480949/10000000000) (imul_nn (2791942193/5000000000) (5598888483/10000000000) pt46.1 hd4.1 (by norm_num)) (imul_nx (-303296233/5000000000) (303296233/5000000000) pt46.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2173892641/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7853579723/10000000000) := sin_encl2 _ (2717/512) (iadd (-2173892641/2500000000) (-7853579723/10000000000) (imul_py (-8285677267/10000000000) (-413173651/500000000) pt46.2 hd4.1 (by norm_num)) (imul_px (-409893297/10000000000) (409893297/10000000000) pt46.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (62216149/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6205480949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2173892641/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7853579723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (879868831/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1304542153/5000000000) := imul_nn (879868831/5000000000) (1304542153/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-457004801/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2776658521/10000000000) := imul_px (-457004801/1250000000) (-2776658521/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1373716023/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7620446383/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3310275607/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2756704259/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (5290222418167819929/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (266683862090477843/12800000000000000) := imul_nn (5290222418167819929/256000000000000000) (266683862090477843/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (475889/262144) (520463/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (973/512) (22287/262144) (by norm_num) hx5
  have hc5r : (-505126423/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-605118811/2500000000) := cos_encl2 _ (973/512) (isub (-505126423/1250000000) (-605118811/2500000000) (imul_py (-3236591907/10000000000) (-3224894721/10000000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-804419477/10000000000) (804419477/10000000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9152373091/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434226597/2500000000) := sin_encl2 _ (973/512) (iadd (9152373091/10000000000) (2434226597/2500000000) (imul_nn (9427542173/10000000000) (4730868653/5000000000) pt47.2 hd5.1 (by norm_num)) (imul_nx (-137584541/5000000000) (137584541/5000000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-505126423/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-605118811/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9152373091/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2434226597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1477862441/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-361945261/5000000000) := imul_px (-1477862441/10000000000) (-361945261/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2737196407/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (890235567/2500000000) := imul_nn (2737196407/10000000000) (890235567/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (4017001651/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6896555861/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3023736007/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4537175393/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6r : (5889513375349546727/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (593789088102472373/25600000000000000) := imul_nn (5889513375349546727/256000000000000000) (593789088102472373/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1089563/262144) (1139173/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4353/1024) (24805/262144) (by norm_num) hx6
  have hc6r : (-2649707647/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44811483/125000000) := cos_encl2 _ (4353/1024) (isub (-2649707647/5000000000) (-44811483/125000000) (imul_py (-4452132643/10000000000) (-4432201291/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-847282651/10000000000) (847282651/10000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-18311567/19531250) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4246441259/5000000000) := sin_encl2 _ (4353/1024) (iadd (-18311567/19531250) (-4246441259/5000000000) (imul_py (-4477122819/5000000000) (-557134949/625000000) pt48.2 hd6.1 (by norm_num)) (imul_nx (-210638333/5000000000) (210638333/5000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2649707647/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-44811483/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-18311567/19531250) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4246441259/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-216169107/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-467558121/5000000000) := imul_px (-216169107/1250000000) (-467558121/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3059504751/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2215345223/10000000000) := imul_px (-3059504751/10000000000) (-2215345223/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (457529759/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5961439619/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2987967263/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6859005563/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7r : (6396206659941743773/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (806093279246532507/32000000000000000) := imul_nn (6396206659941743773/256000000000000000) (806093279246532507/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 3 (1608417/262144) (1662239/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1597/256) (26911/262144) (by norm_num) hx7
  have hc7r : (9891198501/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5018000817/5000000000) := cos_encl2 _ (1597/256) (isub (9891198501/10000000000) (5018000817/5000000000) (imul_nn (1242160039/1250000000) (9989919823/10000000000) pt49.1 hd7.1 (by norm_num)) (imul_nx (-46081811/10000000000) (46081811/10000000000) pt49.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-73721403/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (115802803/2000000000) := sin_encl2 _ (1597/256) (iadd (-73721403/500000000) (115802803/2000000000) (imul_py (-224444841/5000000000) (-446524363/10000000000) pt49.2 hd7.1 (by norm_num)) (imul_px (-512769189/5000000000) (512769189/5000000000) pt49.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9891198501/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5018000817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-73721403/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (115802803/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (574599337/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1487115361/5000000000) := imul_nn (574599337/2500000000) (1487115361/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-436955811/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (4289859/250000000) := imul_px (-436955811/10000000000) (4289859/250000000) hp7 hs7 (by norm_num)
  have hS7 : (4586046143/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8935670341/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (637752863/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (7030599923/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1675438189/5000000000) (-229302307/2000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (1023580889/312500000) (45506656533/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (4022195359/2500000000) (10409807527/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (22746246753/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (22137283317/2000000000) := iadd (22746246753/5000000000) (22137283317/2000000000) (iadd (2940371207/1000000000) (89866801531/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (29442057953/5000000000) (57837522481/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-659118743/2500000000) (-637752863/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (-3058690677/10000000000) (30029013/250000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (58320708249/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (121370210611/10000000000) := isub (58320708249/10000000000) (121370210611/10000000000) (isub (59521868769/10000000000) (59155759967/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1115336521/10000000000) (-574599337/10000000000) hM hr7 (by norm_num)
  have u2 := imul_px (-5656529523/10000000000) (1110671307/5000000000) hT hi7 (by norm_num)
  have hY := iadd (-1692966511/2500000000) (1646743277/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (29511062823/10000000000) (1203198317/312500000) hT hr7 (by norm_num)
  have v2 := imul_nx (-12869577/2000000000) (16385843/1000000000) hM hi7 (by norm_num)
  have hYI := isub (29347204393/10000000000) (38566694029/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1678623657227/10000000000) (-412544593811/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (3287/1024) (1657/256) hT h2s (by norm_num)
  have g1 := imul_py (-499261405201/10000000000) (-189638280069/5000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-1414132381/5000000000) (1110671307/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-502089669963/10000000000) (-378165888831/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1475553141/2000000000) (1203198317/625000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (-5760847043/2000000000) (73348436151/10000000000) hw hi7 (by norm_num)
  have hZI := isub (-32985335223/5000000000) (48055408287/10000000000) g3 g4 (by norm_num)
  have hPR2 : (38691863891/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (5478518737/500000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (38251996109/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (107268696609/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (38691863891/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (38251996109/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (5/8) (3/4) (1657/128) (4972031/16777216) (38691863891/10000000000) (38251996109/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1657/128) ≤ t) (h4 : t ≤ (6655/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1657/128) ≤ t ∧ t ≤ (6655/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp17 rp18 h1 h2
  have hx2r : (574272439093143099/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (461289448663235027/51200000000000000) := imul_nn (574272439093143099/64000000000000000) (461289448663235027/51200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (705073/262144) (714703/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2773/1024) (4815/262144) (by norm_num) hx2
  have hc2r : (-8937327/9765625) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4497978153/5000000000) := cos_encl2 _ (2773/1024) (isub (-8937327/9765625) (-4497978153/5000000000) (imul_py (-1134331871/1250000000) (-4536562093/5000000000) pt67.1 hd2.1 (by norm_num)) (imul_px (-1929197/250000000) (1929197/250000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4033876293/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (4367947299/10000000000) := sin_encl2 _ (2773/1024) (iadd (4033876293/10000000000) (4367947299/10000000000) (imul_nn (840111489/2000000000) (4201266147/10000000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-2604393/156250000) (2604393/156250000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8937327/9765625) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4497978153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4033876293/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4367947299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3235658761/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-60914103/100000000) := imul_px (-3235658761/5000000000) (-60914103/100000000) hp2 hc2 (by norm_num)
  have hi2 : (2731448971/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (772151471/2500000000) := imul_nn (2731448971/10000000000) (772151471/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1764341239/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (39085897/100000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2731448971/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (772151471/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3r : (910200281160756973/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1462252956218437669/102400000000000000) := imul_nn (910200281160756973/64000000000000000) (1462252956218437669/102400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1735925/1048576) (1796875/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1725/1024) (30475/1048576) (by norm_num) hx3
  have hc3r : (-356010023/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-846054161/10000000000) := cos_encl2 _ (1725/1024) (isub (-356010023/2500000000) (-846054161/10000000000) (imul_py (-1135286863/10000000000) (-113480739/1000000000) pt68.1 hd3.1 (by norm_num)) (imul_px (-288753229/10000000000) (288753229/10000000000) pt68.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9898156039/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4984171143/5000000000) := sin_encl2 _ (1725/1024) (iadd (9898156039/10000000000) (4984171143/5000000000) (imul_nn (9931151137/10000000000) (2483836797/2500000000) pt68.2 hd3.1 (by norm_num)) (imul_nx (-16497549/5000000000) (16497549/5000000000) pt68.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-356010023/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-846054161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9898156039/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4984171143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-822170171/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-456055143/10000000000) := imul_px (-822170171/10000000000) (-456055143/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5335479899/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2877613391/5000000000) := imul_nn (5335479899/10000000000) (2877613391/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2706512307/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3452534557/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (806692887/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4421916333/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp23 rp24 h1 h2
  have hx4r : (1148544878187056703/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (92257889732587909/5120000000000000) := imul_nn (1148544878187056703/64000000000000000) (92257889732587909/5120000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (705073/131072) (714703/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (2773/512) (4815/131072) (by norm_num) hx4
  have hc4r : (3092699129/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3374990653/5000000000) := cos_encl2 _ (2773/512) (isub (3092699129/5000000000) (3374990653/5000000000) (imul_nn (6465507009/10000000000) (1293974511/2000000000) pt69.1 hd4.1 (by norm_num)) (imul_nx (-280108751/10000000000) (280108751/10000000000) pt69.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-30713603/39062500) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3691094469/5000000000) := sin_encl2 _ (2773/512) (iadd (-30713603/39062500) (-3691094469/5000000000) (imul_py (-381250407/500000000) (-3809931583/5000000000) pt69.2 hd4.1 (by norm_num)) (imul_px (-59418557/2500000000) (59418557/2500000000) pt69.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3092699129/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3374990653/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-30713603/39062500) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3691094469/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2836016701/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1687495729/5000000000) := imul_nn (2836016701/10000000000) (1687495729/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1965671061/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-211546717/625000000) := imul_px (-1965671061/5000000000) (-211546717/625000000) hp4 hs4 (by norm_num)
  have hS4 : (346408063/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1365505203/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1033896687/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2729542597/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp26 rp27 h1 h2
  have hx5r : (2666838620901757719/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (214216186145097169/10240000000000000) := imul_nn (2666838620901757719/128000000000000000) (214216186145097169/10240000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1040549/524288) (1085275/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (519/256) (22363/524288) (by norm_num) hx5
  have hc5r : (-2395685923/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4021653339/10000000000) := cos_encl2 _ (519/256) (isub (-2395685923/5000000000) (-4021653339/10000000000) (imul_py (-4408517771/10000000000) (-2202253707/5000000000) pt70.1 hd5.1 (by norm_num)) (imul_px (-15314163/400000000) (15314163/400000000) pt70.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1097449121/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (572740017/625000000) := sin_encl2 _ (519/256) (iadd (1097449121/1250000000) (572740017/625000000) (imul_nn (8967634051/10000000000) (8975799189/10000000000) pt70.2 hd5.1 (by norm_num)) (imul_nx (-188041083/10000000000) (188041083/10000000000) pt70.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2395685923/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4021653339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1097449121/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (572740017/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1071383731/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-406606043/2500000000) := imul_px (-1071383731/5000000000) (-406606043/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (3550614889/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4098195547/10000000000) := imul_nn (3550614889/10000000000) (4098195547/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1699880773/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5201101843/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7686201637/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9557280741/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6r : (2968945440509339497/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (476966370708745159/20480000000000000) := imul_nn (2968945440509339497/128000000000000000) (476966370708745159/20480000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2278203/524288) (2327749/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2249/512) (24773/524288) (by norm_num) hx6
  have hc6r : (-3592419061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2691811629/10000000000) := cos_encl2 _ (2249/512) (isub (-3592419061/10000000000) (-2691811629/10000000000) (imul_py (-3143870123/10000000000) (-3140360567/10000000000) pt71.1 hd6.1 (by norm_num)) (imul_nx (-224274469/5000000000) (224274469/5000000000) pt71.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9641499211/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1866760329/2000000000) := sin_encl2 _ (2249/512) (iadd (-9641499211/10000000000) (-1866760329/2000000000) (imul_py (-9492948997/10000000000) (-9482351859/10000000000) pt71.2 hd6.1 (by norm_num)) (imul_nx (-74275107/5000000000) (74275107/5000000000) pt71.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-3592419061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2691811629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9641499211/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1866760329/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-733299711/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-98250421/1000000000) := imul_px (-733299711/5000000000) (-98250421/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3936126863/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-340681321/1000000000) := imul_px (-3936126863/10000000000) (-340681321/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (483290531/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4218597633/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1875037387/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6150467531/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp32 rp33 h1 h2
  have hx7r : (3224373116983106003/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (647501602098451881/25600000000000000) := imul_nn (3224373116983106003/128000000000000000) (647501602098451881/25600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (30135/524288) (84041/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (223/2048) (26953/524288) (by norm_num) hx7
  have hc7r : (9871774141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998321867/5000000000) := cos_encl2 _ (223/2048) (isub (9871774141/10000000000) (4998321867/5000000000) (imul_nn (9927640913/10000000000) (4970388481/5000000000) pt72.1 hd7.1 (by norm_num)) (imul_px (-13966693/2500000000) (13966693/2500000000) pt72.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (71779711/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (798879949/5000000000) := sin_encl2 _ (223/2048) (iadd (71779711/1250000000) (798879949/5000000000) (imul_nn (542640391/5000000000) (271679201/2500000000) pt72.2 hd7.1 (by norm_num)) (imul_px (-255521547/5000000000) (255521547/5000000000) pt72.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9871774141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4998321867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (71779711/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (798879949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (660780763/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3778377609/10000000000) := imul_nn (660780763/2000000000) (3778377609/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (96093471/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (603896707/10000000000) := imul_nn (96093471/5000000000) (603896707/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5237065939/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3998487621/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (985565429/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3377182119/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-3998487621/10000000000) (-572804087/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (5103380987/1000000000) (87793542977/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (4625465341/2000000000) (26448643263/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (35081324477/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (27987742473/2500000000) := iadd (35081324477/5000000000) (27987742473/2500000000) (iadd (47035322249/10000000000) (85502326629/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (67795455163/10000000000) (51972529527/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-3377182119/10000000000) (-3449479/20000000) hM hI7 (by norm_num)
  have f3 := icmul (672654297/5000000000) (4227276949/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (32646458857/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (105976932579/10000000000) := isub (32646458857/5000000000) (105976932579/10000000000) (isub (69520194663/10000000000) (107322241173/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-377837761/2000000000) (-1445457919/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (1243960011/5000000000) (3924738853/5000000000) hT hi7 (by norm_num)
  have hY := iadd (598731217/10000000000) (6404019787/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8554013471/2000000000) (24555764637/5000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-150974177/5000000000) (-84081787/10000000000) hM hi7 (by norm_num)
  have hYI := isub (21427074571/5000000000) (12353369407/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1692304725647/10000000000) (-838999328613/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (8123779297/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-639416628299/10000000000) (-554394616517/10000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (0) (490592357/5000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-639416628299/10000000000) (-553413431803/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (153473529/250000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-51098862553/5000000000) (-32248943061/10000000000) hw hi7 (by norm_num)
  have hZI := isub (32248943061/10000000000) (54168333133/5000000000) g3 g4 (by norm_num)
  have hPR2 : (29674268171/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (13132918643/1250000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5121261861/1250000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (42919790113/5000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (29674268171/5000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5121261861/1250000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (9/16) (6655/512) (3170597/8388608) (29674268171/5000000000) (5121261861/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (6655/512) ≤ t) (h4 : t ≤ (3341/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6655/512) ≤ t ∧ t ≤ (3341/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp17 rp18 h1 h2
  have hx2r : (461289448662023817/51200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1157902365126873197/128000000000000000) := imul_nn (461289448662023817/51200000000000000) (1157902365126873197/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2858763/1048576) (2897141/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5621/2048) (19189/1048576) (by norm_num) hx2
  have hc2r : (-9293142867/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9150095263/10000000000) := cos_encl2 _ (5621/2048) (isub (-9293142867/10000000000) (-9150095263/10000000000) (imul_py (-1152798899/1250000000) (-4610423469/5000000000) pt73.1 hd2.1 (by norm_num)) (imul_px (-2830067/400000000) (2830067/400000000) pt73.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3696782117/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2017485029/5000000000) := sin_encl2 _ (5621/2048) (iadd (3696782117/10000000000) (2017485029/5000000000) (imul_nn (3865552397/10000000000) (1933099889/5000000000) pt73.2 hd2.1 (by norm_num)) (imul_nx (-4219257/250000000) (4219257/250000000) pt73.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9293142867/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9150095263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3696782117/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2017485029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-657124589/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3097891021/5000000000) := imul_px (-657124589/1000000000) (-3097891021/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2503193201/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2853155363/10000000000) := imul_nn (2503193201/10000000000) (2853155363/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (342875411/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1902108979/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2503193201/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2853155363/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3r : (731126478108006959/51200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3670463656443125659/256000000000000000) := imul_nn (731126478108006959/51200000000000000) (3670463656443125659/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (449051/262144) (464357/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (223/128) (7653/262144) (by norm_num) hx3
  have hc3r : (-498298617/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-708572407/5000000000) := cos_encl2 _ (223/128) (isub (-498298617/2500000000) (-708572407/5000000000) (imul_py (-1705533041/10000000000) (-1704806241/10000000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-287661427/10000000000) (287661427/10000000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2449873603/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4951637819/5000000000) := sin_encl2 _ (223/128) (iadd (2449873603/2500000000) (4951637819/5000000000) (imul_nn (307790173/312500000) (4926742257/5000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-12447781/2500000000) (12447781/2500000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-498298617/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-708572407/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2449873603/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4951637819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1150771699/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-763894571/10000000000) := imul_px (-1150771699/10000000000) (-763894571/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1320574389/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1429415131/2500000000) := imul_nn (1320574389/2500000000) (1429415131/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (2277982411/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3040323387/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7785490757/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8570815887/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp23 rp24 h1 h2
  have hx4r : (922578897324666549/51200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (231580473025226299/12800000000000000) := imul_nn (922578897324666549/51200000000000000) (231580473025226299/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5717527/1048576) (5794281/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5621/1024) (38377/1048576) (by norm_num) hx4
  have hc4r : (6744811533/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7271492903/10000000000) := cos_encl2 _ (5621/1024) (isub (6744811533/10000000000) (7271492903/10000000000) (imul_nn (7005804579/10000000000) (7010499857/10000000000) pt75.1 hd4.1 (by norm_num)) (imul_nx (-130496523/5000000000) (130496523/5000000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1477539951/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858720861/1250000000) := sin_encl2 _ (5621/1024) (iadd (-1477539951/2000000000) (-858720861/1250000000) (imul_py (-3565560677/5000000000) (-7126345289/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-256578401/10000000000) (256578401/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (6744811533/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7271492903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1477539951/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-858720861/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3092508737/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3635747319/10000000000) := imul_nn (3092508737/10000000000) (3635747319/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3693850759/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3149801001/10000000000) := imul_px (-3693850759/10000000000) (-3149801001/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1342622787/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3338035353/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2045819999/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2710507443/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp26 rp27 h1 h2
  have hx5r : (2142161861448545277/102400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (537713206544530159/25600000000000000) := imul_nn (2142161861448545277/102400000000000000) (537713206544530159/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1085139/524288) (1129773/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2163/1024) (22317/524288) (by norm_num) hx5
  have hc5r : (-1379763933/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-478485757/1000000000) := cos_encl2 _ (2163/1024) (isub (-1379763933/2500000000) (-478485757/1000000000) (imul_py (-1288572851/2500000000) (-2574810949/5000000000) pt76.1 hd5.1 (by norm_num)) (imul_px (-45595541/1250000000) (45595541/1250000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2085539897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8788721147/10000000000) := sin_encl2 _ (2163/1024) (iadd (2085539897/2500000000) (8788721147/10000000000) (imul_nn (85615587/100000000) (1713864407/2000000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-27424889/1250000000) (27424889/1250000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1379763933/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-478485757/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2085539897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8788721147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-617049429/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-120942299/625000000) := imul_px (-617049429/2500000000) (-120942299/625000000) hp5 hc5 (by norm_num)
  have hi5 : (3373709481/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3930437109/10000000000) := imul_nn (3373709481/10000000000) (3930437109/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (362786679/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2370496961/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7465349479/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1870290399/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6r : (2384831853541298051/102400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1197253677338781049/51200000000000000) := imul_nn (2384831853541298051/102400000000000000) (1197253677338781049/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1163871/262144) (1188769/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4595/1024) (12449/262144) (by norm_num) hx6
  have hc6r : (-1347398979/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-353291187/2000000000) := cos_encl2 _ (4595/1024) (isub (-1347398979/5000000000) (-353291187/2000000000) (imul_py (-139492831/625000000) (-2229368597/10000000000) pt77.1 hd6.1 (by norm_num)) (imul_nx (-231456331/5000000000) (231456331/5000000000) pt77.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4926871673/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2407692733/2500000000) := sin_encl2 _ (4595/1024) (iadd (-4926871673/5000000000) (-2407692733/2500000000) (imul_py (-4873876487/5000000000) (-1217095163/1250000000) pt77.2 hd6.1 (by norm_num)) (imul_nx (-26497593/2500000000) (26497593/2500000000) pt77.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1347398979/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-353291187/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4926871673/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2407692733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1100147021/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-3223759/50000000) := imul_px (-1100147021/10000000000) (-3223759/50000000) hp6 hc6 (by norm_num)
  have hi6 : (-4022775197/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-219700389/625000000) := imul_px (-4022775197/10000000000) (-219700389/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1802146411/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2048121061/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1721287141/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5836245771/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp32 rp33 h1 h2
  have hx7r : (2590006408391378449/102400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1625321451999194391/64000000000000000) := imul_nn (2590006408391378449/102400000000000000) (1625321451999194391/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (167709/1048576) (275683/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (433/2048) (53987/1048576) (by norm_num) hx7
  have hc7r : (9656322569/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2471343141/2500000000) := cos_encl2 _ (433/2048) (isub (9656322569/10000000000) (2471343141/2500000000) (imul_nn (9764368107/10000000000) (4888663513/5000000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-54022769/5000000000) (54022769/5000000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (398091107/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601937067/10000000000) := sin_encl2 _ (433/2048) (iadd (398091107/2500000000) (2601937067/10000000000) (imul_nn (1047880019/5000000000) (2098541457/10000000000) pt78.2 hd7.1 (by norm_num)) (imul_px (-50339561/1000000000) (50339561/1000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9656322569/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2471343141/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (398091107/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2601937067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (40397451/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (934080261/2500000000) := imul_nn (40397451/125000000) (934080261/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (266467751/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (61465009/625000000) := imul_nn (266467751/5000000000) (61465009/625000000) hp7 hs7 (by norm_num)
  have hS7 : (5033942491/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3916281583/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (496938723/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1363937183/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-3916281583/10000000000) (-2202349839/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (12918465631/2500000000) (89002229071/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (282782157/125000000) (6538561827/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (70380153501/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (5647706327/500000000) := iadd (70380153501/10000000000) (5647706327/500000000) (iadd (47757580941/10000000000) (1356248113/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4089463779/625000000) (102221068507/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1704921479/5000000000) (-173928553/1000000000) hM hI7 (by norm_num)
  have f3 := icmul (1865274257/5000000000) (430255063/625000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (30143312493/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (101900362951/10000000000) := isub (30143312493/5000000000) (101900362951/10000000000) (isub (33585352997/5000000000) (21126182293/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-934080261/5000000000) (-282782157/2000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (1731780159/2500000000) (802166387/625000000) hT hi7 (by norm_num)
  have hY := iadd (2529480057/5000000000) (11420751407/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21003518469/5000000000) (24380954313/5000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-61465009/1250000000) (-116579641/5000000000) hM hi7 (by norm_num)
  have hYI := isub (2112009811/500000000) (24626814349/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-853020706177/5000000000) (-845839862823/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (16313476563/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-159357960773/2500000000) (-109343278119/2000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (0) (64173311/400000000) hwi hi7 (by norm_num)
  have hZ := iadd (-159357960773/2500000000) (-27255602891/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (6095238579/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-20972370153/1250000000) (-90155618381/10000000000) hw hi7 (by norm_num)
  have hZI := isub (90155618381/10000000000) (173874199803/10000000000) g3 g4 (by norm_num)
  have hPR2 : (28540651737/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (12991902153/1250000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1147909119/312500000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (5178137237/625000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28540651737/5000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1147909119/312500000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (9/16) (3341/256) (3170597/8388608) (28540651737/5000000000) (1147909119/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

end RB2_H_c3
end EM

#print axioms EM.RB2_H_c3.tile0
#print axioms EM.RB2_H_c3.tile1
#print axioms EM.RB2_H_c3.tile2
#print axioms EM.RB2_H_c3.tile3
#print axioms EM.RB2_H_c3.tile4
#print axioms EM.RB2_H_c3.tile5
#print axioms EM.RB2_H_c3.tile6
#print axioms EM.RB2_H_c3.tile7
#print axioms EM.RB2_H_c3.tile8
#print axioms EM.RB2_H_c3.tile9
