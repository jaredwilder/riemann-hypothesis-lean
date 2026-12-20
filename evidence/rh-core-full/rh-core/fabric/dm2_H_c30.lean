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
namespace RB2_H_c30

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

theorem pt0 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4460688621/5000000000) ≤ Real.cos (2737/1024) ∧ Real.cos (2737/1024) ≤ (-8921377241/10000000000)) ∧ ((903527047/2000000000) ≤ Real.sin (2737/1024) ∧ Real.sin (2737/1024) ≤ (1129408809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9285269253/10000000000) ≤ Real.cos (779/2048) ∧ Real.cos (779/2048) ≤ (4642634627/5000000000)) ∧ ((742530131/2000000000) ≤ Real.sin (779/2048) ∧ Real.sin (779/2048) ≤ (116020333/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9447408083/10000000000) ≤ Real.cos (3559/1024) ∧ Real.cos (3559/1024) ≤ (-4723704041/5000000000)) ∧ ((-409772813/1250000000) ≤ Real.sin (3559/1024) ∧ Real.sin (3559/1024) ≤ (-3278182503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4807615843/5000000000) ≤ Real.cos (6149/1024) ∧ Real.cos (6149/1024) ≤ (9615231687/10000000000)) ∧ ((-549447709/2000000000) ≤ Real.sin (6149/1024) ∧ Real.sin (6149/1024) ≤ (-171702409/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-712645039/2500000000) ≤ Real.cos (3809/2048) ∧ Real.cos (3809/2048) ≤ (-570116031/2000000000)) ∧ ((1198137831/1250000000) ≤ Real.sin (3809/2048) ∧ Real.sin (3809/2048) ≤ (9585102649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2104318723/2500000000) ≤ Real.cos (3801/1024) ∧ Real.cos (3801/1024) ≤ (-8417274891/10000000000)) ∧ ((-2699513077/5000000000) ≤ Real.sin (3801/1024) ∧ Real.sin (3801/1024) ≤ (-5399026153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5922129561/10000000000) ≤ Real.cos (10949/2048) ∧ Real.cos (10949/2048) ≤ (2961064781/5000000000)) ∧ ((-8057814931/10000000000) ≤ Real.sin (10949/2048) ∧ Real.sin (10949/2048) ≤ (-805781493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1359635751/5000000000) ≤ Real.cos (3781/2048) ∧ Real.cos (3781/2048) ≤ (-2719271501/10000000000)) ∧ ((9623178399/10000000000) ≤ Real.sin (3781/2048) ∧ Real.sin (3781/2048) ≤ (12028973/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4980489561/5000000000) ≤ Real.cos (6253/2048) ∧ Real.cos (6253/2048) ≤ (-9960979121/10000000000)) ∧ ((882550249/10000000000) ≤ Real.sin (6253/2048) ∧ Real.sin (6253/2048) ≤ (3530201/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-5216764173/10000000000) ≤ Real.cos (8527/2048) ∧ Real.cos (8527/2048) ≤ (-1304191043/2500000000)) ∧ ((-8531434321/10000000000) ≤ Real.sin (8527/2048) ∧ Real.sin (8527/2048) ≤ (-106642929/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1153351363/2500000000) ≤ Real.cos (10633/2048) ∧ Real.cos (10633/2048) ≤ (4613405453/10000000000)) ∧ ((-8872231407/10000000000) ≤ Real.sin (10633/2048) ∧ Real.sin (10633/2048) ≤ (-4436115703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9910007201/10000000000) ≤ Real.cos (12593/2048) ∧ Real.cos (12593/2048) ≤ (4955003601/5000000000)) ∧ ((-10708523/80000000) ≤ Real.sin (12593/2048) ∧ Real.sin (12593/2048) ≤ (-669282687/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((3621622511/5000000000) ≤ Real.cos (779/1024) ∧ Real.cos (779/1024) ≤ (7243245023/10000000000)) ∧ ((1378918439/2000000000) ≤ Real.sin (779/1024) ∧ Real.sin (779/1024) ≤ (1723648049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4905399951/5000000000) ≤ Real.cos (6833/2048) ∧ Real.cos (6833/2048) ≤ (-9810799901/10000000000)) ∧ ((-968014113/5000000000) ≤ Real.sin (6833/2048) ∧ Real.sin (6833/2048) ≤ (-77441129/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((4625213313/5000000000) ≤ Real.cos (399/1024) ∧ Real.cos (399/1024) ≤ (9250426627/10000000000)) ∧ ((1899316141/5000000000) ≤ Real.sin (399/1024) ∧ Real.sin (399/1024) ≤ (3798632283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-1176456103/1250000000) ≤ Real.cos (1785/512) ∧ Real.cos (1785/512) ≤ (-9411648823/10000000000)) ∧ ((-3379477241/10000000000) ≤ Real.sin (1785/512) ∧ Real.sin (1785/512) ≤ (-84486931/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((2411691233/2500000000) ≤ Real.cos (6161/1024) ∧ Real.cos (6161/1024) ≤ (9646764933/10000000000)) ∧ ((-329296749/1250000000) ≤ Real.sin (6161/1024) ∧ Real.sin (6161/1024) ≤ (-2634373991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-2972033049/10000000000) ≤ Real.cos (3835/2048) ∧ Real.cos (3835/2048) ≤ (-371504131/1250000000)) ∧ ((2387035551/2500000000) ≤ Real.sin (3835/2048) ∧ Real.sin (3835/2048) ≤ (1909628441/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-8339982533/10000000000) ≤ Real.cos (7631/2048) ∧ Real.cos (7631/2048) ≤ (-2084995633/2500000000)) ∧ ((-1379417707/2500000000) ≤ Real.sin (7631/2048) ∧ Real.sin (7631/2048) ≤ (-5517670827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((3017815977/5000000000) ≤ Real.cos (5489/1024) ∧ Real.cos (5489/1024) ≤ (1207126391/2000000000)) ∧ ((-7973151631/10000000000) ≤ Real.sin (5489/1024) ∧ Real.sin (5489/1024) ≤ (-797315163/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((8579395543/10000000000) ≤ Real.cos (1105/2048) ∧ Real.cos (1105/2048) ≤ (1072424443/1250000000)) ∧ ((5137506409/10000000000) ≤ Real.sin (1105/2048) ∧ Real.sin (1105/2048) ≤ (513750641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-2873972767/10000000000) ≤ Real.cos (1907/1024) ∧ Real.cos (1907/1024) ≤ (-1436986383/5000000000)) ∧ ((1915622933/2000000000) ≤ Real.sin (1907/1024) ∧ Real.sin (1907/1024) ≤ (4789057333/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-9974257511/10000000000) ≤ Real.cos (6287/2048) ∧ Real.cos (6287/2048) ≤ (-997425751/1000000000)) ∧ ((717068409/10000000000) ≤ Real.sin (6287/2048) ∧ Real.sin (6287/2048) ≤ (71706841/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-2535104299/5000000000) ≤ Real.cos (4281/1024) ∧ Real.cos (4281/1024) ≤ (-5070208597/10000000000)) ∧ ((-8619337839/10000000000) ≤ Real.sin (4281/1024) ∧ Real.sin (4281/1024) ≤ (-4309668919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((2382174717/5000000000) ≤ Real.cos (2667/512) ∧ Real.cos (2667/512) ≤ (952869887/2000000000)) ∧ ((-4396048637/5000000000) ≤ Real.sin (2667/512) ∧ Real.sin (2667/512) ≤ (-8792097273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((9932004449/10000000000) ≤ Real.cos (12629/2048) ∧ Real.cos (12629/2048) ≤ (198640089/200000000)) ∧ ((-291042051/2500000000) ≤ Real.sin (12629/2048) ∧ Real.sin (12629/2048) ≤ (-1164168203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((7117509247/10000000000) ≤ Real.cos (1595/2048) ∧ Real.cos (1595/2048) ≤ (55605541/78125000)) ∧ ((3512159667/5000000000) ≤ Real.sin (1595/2048) ∧ Real.sin (1595/2048) ≤ (1404863867/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-497885489/10000000000) ≤ Real.cos (3319/2048) ∧ Real.cos (3319/2048) ≤ (-31117843/625000000)) ∧ ((9987597811/10000000000) ≤ Real.sin (3319/2048) ∧ Real.sin (3319/2048) ≤ (2496899453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-3732471921/5000000000) ≤ Real.cos (4943/2048) ∧ Real.cos (4943/2048) ≤ (-7464943841/10000000000)) ∧ ((133078343/200000000) ≤ Real.sin (4943/2048) ∧ Real.sin (4943/2048) ≤ (6653917151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 71 128 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 70 128 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 72 128 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 71 128 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 72 128 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 71 128 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-9802197261/10000000000) ≤ Real.cos (3421/1024) ∧ Real.cos (3421/1024) ≤ (-490109863/500000000)) ∧ ((-98956163/500000000) ≤ Real.sin (3421/1024) ∧ Real.sin (3421/1024) ≤ (-1979123259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-898659403/1000000000) ≤ Real.cos (43/16) ∧ Real.cos (43/16) ≤ (-8986594029/10000000000)) ∧ ((438647099/1000000000) ≤ Real.sin (43/16) ∧ Real.sin (43/16) ≤ (4386470991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((1843336671/2000000000) ≤ Real.cos (51/128) ∧ Real.cos (51/128) ≤ (2304170839/2500000000)) ∧ ((3879787097/10000000000) ≤ Real.sin (51/128) ∧ Real.sin (51/128) ≤ (1939893549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-9374803523/10000000000) ≤ Real.cos (3581/1024) ∧ Real.cos (3581/1024) ≤ (-4687401761/5000000000)) ∧ ((-435047751/1250000000) ≤ Real.sin (3581/1024) ∧ Real.sin (3581/1024) ≤ (-3480382007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((9676973413/10000000000) ≤ Real.cos (6173/1024) ∧ Real.cos (6173/1024) ≤ (4838486707/5000000000)) ∧ ((-2521147667/10000000000) ≤ Real.sin (6173/1024) ∧ Real.sin (6173/1024) ≤ (-1260573833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-4131884267/5000000000) ≤ Real.cos (7659/2048) ∧ Real.cos (7659/2048) ≤ (-8263768533/10000000000)) ∧ ((-5631174801/10000000000) ≤ Real.sin (7659/2048) ∧ Real.sin (7659/2048) ≤ (-14077937/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((6151774449/10000000000) ≤ Real.cos (43/8) ∧ Real.cos (43/8) ≤ (123035489/200000000)) ∧ ((-1970971701/2500000000) ≤ Real.sin (43/8) ∧ Real.sin (43/8) ≤ (-7883886803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((1700130137/2000000000) ≤ Real.cos (71/128) ∧ Real.cos (71/128) ≤ (4250325343/5000000000)) ∧ ((1053355361/2000000000) ≤ Real.sin (71/128) ∧ Real.sin (71/128) ≤ (2633388403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-30232739/100000000) ≤ Real.cos (1923/1024) ∧ Real.cos (1923/1024) ≤ (-3023273899/10000000000)) ∧ ((595752593/625000000) ≤ Real.sin (1923/1024) ∧ Real.sin (1923/1024) ≤ (9532041489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-9984516517/10000000000) ≤ Real.cos (395/128) ∧ Real.cos (395/128) ≤ (-2496129129/2500000000)) ∧ ((556264261/10000000000) ≤ Real.sin (395/128) ∧ Real.sin (395/128) ≤ (278132131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-2463211003/5000000000) ≤ Real.cos (2149/512) ∧ Real.cos (2149/512) ≤ (-985284401/2000000000)) ∧ ((-8702319589/10000000000) ≤ Real.sin (2149/512) ∧ Real.sin (2149/512) ≤ (-2175579897/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((491815401/1000000000) ≤ Real.cos (669/128) ∧ Real.cos (669/128) ≤ (4918154011/10000000000)) ∧ ((-1741398991/2000000000) ≤ Real.sin (669/128) ∧ Real.sin (669/128) ≤ (-4353497477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((9951414807/10000000000) ≤ Real.cos (6333/1024) ∧ Real.cos (6333/1024) ≤ (1243926851/1250000000)) ∧ ((-984552353/10000000000) ≤ Real.sin (6333/1024) ∧ Real.sin (6333/1024) ≤ (-30767261/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-683105909/10000000000) ≤ Real.cos (3357/2048) ∧ Real.cos (3357/2048) ≤ (-170776477/2500000000)) ∧ ((9976641033/10000000000) ≤ Real.sin (3357/2048) ∧ Real.sin (3357/2048) ≤ (4988320517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-7590293037/10000000000) ≤ Real.cos (2491/1024) ∧ Real.cos (2491/1024) ≤ (-1897573259/2500000000)) ∧ ((1302112923/2000000000) ≤ Real.sin (2491/1024) ∧ Real.sin (2491/1024) ≤ (813820577/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-9991180837/10000000000) ≤ Real.cos (815/256) ∧ Real.cos (815/256) ≤ (-2497795209/2500000000)) ∧ ((-209943743/5000000000) ≤ Real.sin (815/256) ∧ Real.sin (815/256) ≤ (-83977497/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 71 128 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 70 128 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((-244810419/250000000) ≤ Real.cos (1713/512) ∧ Real.cos (1713/512) ≤ (-9792416759/10000000000)) ∧ ((-253370221/1250000000) ≤ Real.sin (1713/512) ∧ Real.sin (1713/512) ≤ (-2026961767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((1793026/1953125) ≤ Real.cos (835/2048) ∧ Real.cos (835/2048) ≤ (9180293121/10000000000)) ∧ ((1982562623/5000000000) ≤ Real.sin (835/2048) ∧ Real.sin (835/2048) ≤ (3965125247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-2334655949/2500000000) ≤ Real.cos (7183/2048) ∧ Real.cos (7183/2048) ≤ (-1867724759/2000000000)) ∧ ((-3576325713/10000000000) ≤ Real.sin (7183/2048) ∧ Real.sin (7183/2048) ≤ (-223520357/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((4852926489/5000000000) ≤ Real.cos (6185/1024) ∧ Real.cos (6185/1024) ≤ (9705852979/10000000000)) ∧ ((-2407575119/10000000000) ≤ Real.sin (6185/1024) ∧ Real.sin (6185/1024) ≤ (-1203787559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-321810579/1000000000) ≤ Real.cos (243/128) ∧ Real.cos (243/128) ≤ (-3218105789/10000000000)) ∧ ((4734020361/5000000000) ≤ Real.sin (243/128) ∧ Real.sin (243/128) ≤ (9468040723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-4093004947/5000000000) ≤ Real.cos (7687/2048) ∧ Real.cos (7687/2048) ≤ (-8186009893/10000000000)) ∧ ((-5743626209/10000000000) ≤ Real.sin (7687/2048) ∧ Real.sin (7687/2048) ≤ (-179488319/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((313329847/500000000) ≤ Real.cos (5519/1024) ∧ Real.cos (5519/1024) ≤ (6266596941/10000000000)) ∧ ((-7792930309/10000000000) ≤ Real.sin (5519/1024) ∧ Real.sin (5519/1024) ≤ (-1948232577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((8419958193/10000000000) ≤ Real.cos (1167/2048) ∧ Real.cos (1167/2048) ≤ (4209979097/5000000000)) ∧ ((5394840499/10000000000) ≤ Real.sin (1167/2048) ∧ Real.sin (1167/2048) ≤ (10789681/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-3176467249/10000000000) ≤ Real.cos (3879/2048) ∧ Real.cos (3879/2048) ≤ (-198529203/625000000)) ∧ ((237052283/250000000) ≤ Real.sin (3879/2048) ∧ Real.sin (3879/2048) ≤ (9482091321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-1998475011/2000000000) ≤ Real.cos (3177/1024) ∧ Real.cos (3177/1024) ≤ (-4996187527/5000000000)) ∧ ((78087329/2000000000) ≤ Real.sin (3177/1024) ∧ Real.sin (3177/1024) ≤ (195218323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-4776988569/10000000000) ≤ Real.cos (8631/2048) ∧ Real.cos (8631/2048) ≤ (-597123571/1250000000)) ∧ ((-2196309123/2500000000) ≤ Real.sin (8631/2048) ∧ Real.sin (8631/2048) ≤ (-8785236491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((5066229763/10000000000) ≤ Real.cos (10739/2048) ∧ Real.cos (10739/2048) ≤ (1266557441/2500000000)) ∧ ((-8621677099/10000000000) ≤ Real.sin (10739/2048) ∧ Real.sin (10739/2048) ≤ (-4310838549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((9967183093/10000000000) ≤ Real.cos (6351/1024) ∧ Real.cos (6351/1024) ≤ (4983591547/5000000000)) ∧ ((-809482043/10000000000) ≤ Real.sin (6351/1024) ∧ Real.sin (6351/1024) ≤ (-404741021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((1371111271/2000000000) ≤ Real.cos (835/1024) ∧ Real.cos (835/1024) ≤ (1713889089/2500000000)) ∧ ((1820050601/2500000000) ≤ Real.sin (835/1024) ∧ Real.sin (835/1024) ≤ (1456040481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-868091159/10000000000) ≤ Real.cos (3395/2048) ∧ Real.cos (3395/2048) ≤ (-434045579/5000000000)) ∧ ((311320301/312500000) ≤ Real.sin (3395/2048) ∧ Real.sin (3395/2048) ≤ (9962249633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-1928222453/2500000000) ≤ Real.cos (5021/2048) ∧ Real.cos (5021/2048) ≤ (-7712889811/10000000000)) ∧ ((1591212799/2500000000) ≤ Real.sin (5021/2048) ∧ Real.sin (5021/2048) ≤ (6364851197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-1247671737/1250000000) ≤ Real.cos (6559/2048) ∧ Real.cos (6559/2048) ≤ (-1996274779/2000000000)) ∧ ((-610061601/10000000000) ≤ Real.sin (6559/2048) ∧ Real.sin (6559/2048) ≤ (-762577/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 72 128 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 71 128 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 72 128 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 71 128 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-4952668733/5000000000) ≤ Real.cos (1679/512) ∧ Real.cos (1679/512) ≤ (-1981067493/2000000000)) ∧ ((-1372694323/10000000000) ≤ Real.sin (1679/512) ∧ Real.sin (1679/512) ≤ (-686347161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-2129022723/2500000000) ≤ Real.cos (663/256) ∧ Real.cos (663/256) ≤ (-8516090891/10000000000)) ∧ ((131044353/250000000) ≤ Real.sin (663/256) ∧ Real.sin (663/256) ≤ (5241774121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((9623190511/10000000000) ≤ Real.cos (141/512) ∧ Real.cos (141/512) ≤ (601449407/625000000)) ∧ ((543845727/2000000000) ≤ Real.sin (141/512) ∧ Real.sin (141/512) ≤ (679807159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((9155010773/10000000000) ≤ Real.cos (3005/512) ∧ Real.cos (3005/512) ≤ (4577505387/5000000000)) ∧ ((-4023155197/10000000000) ≤ Real.sin (3005/512) ∧ Real.sin (3005/512) ≤ (-1005788799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-9158827981/10000000000) ≤ Real.cos (455/128) ∧ Real.cos (455/128) ≤ (-457941399/500000000)) ∧ ((-2007228813/5000000000) ≤ Real.sin (455/128) ∧ Real.sin (455/128) ≤ (-32115661/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((4500400959/10000000000) ≤ Real.cos (10607/2048) ∧ Real.cos (10607/2048) ≤ (14063753/31250000)) ∧ ((-4465041747/5000000000) ≤ Real.sin (10607/2048) ∧ Real.sin (10607/2048) ≤ (-8930083493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((9174869/9765625) ≤ Real.cos (179/512) ∧ Real.cos (179/512) ≤ (9395065857/10000000000)) ∧ ((856327097/2500000000) ≤ Real.sin (179/512) ∧ Real.sin (179/512) ≤ (3425308389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-468085831/5000000000) ≤ Real.cos (3409/2048) ∧ Real.cos (3409/2048) ≤ (-936171661/10000000000)) ∧ ((4978041347/5000000000) ≤ Real.sin (3409/2048) ∧ Real.sin (3409/2048) ≤ (1991216539/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-1923844259/2000000000) ≤ Real.cos (5867/2048) ∧ Real.cos (5867/2048) ≤ (-4809610647/5000000000)) ∧ ((2733236487/10000000000) ≤ Real.sin (5867/2048) ∧ Real.sin (5867/2048) ≤ (341654561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 37 64 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 36 64 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((2756926837/10000000000) ≤ Real.cos (10223/2048) ∧ Real.cos (10223/2048) ≤ (1378463419/5000000000)) ∧ ((-2403114573/2500000000) ≤ Real.sin (10223/2048) ∧ Real.sin (10223/2048) ≤ (-9612458291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 37 64 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 36 64 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((4714063503/5000000000) ≤ Real.cos (3043/512) ∧ Real.cos (3043/512) ≤ (9428127007/10000000000)) ∧ ((-3333229839/10000000000) ≤ Real.sin (3043/512) ∧ Real.sin (3043/512) ≤ (-1666614919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 37 64 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 36 64 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((68169273/80000000) ≤ Real.cos (141/256) ∧ Real.cos (141/256) ≤ (4260579563/5000000000)) ∧ ((5233531041/10000000000) ≤ Real.sin (141/256) ∧ Real.sin (141/256) ≤ (2616765521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 37 64 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 36 64 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((1830397721/10000000000) ≤ Real.cos (355/256) ∧ Real.cos (355/256) ≤ (915198861/5000000000)) ∧ ((9831055089/10000000000) ≤ Real.sin (355/256) ∧ Real.sin (355/256) ≤ (983105509/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 37 64 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 36 64 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-4946088211/5000000000) ≤ Real.cos (6735/2048) ∧ Real.cos (6735/2048) ≤ (-9892176421/10000000000)) ∧ ((-5720817/39062500) ≤ Real.sin (6735/2048) ∧ Real.sin (6735/2048) ≤ (-1464529151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((1196562007/1250000000) ≤ Real.cos (601/2048) ∧ Real.cos (601/2048) ≤ (9572496057/10000000000)) ∧ ((180789493/625000000) ≤ Real.sin (601/2048) ∧ Real.sin (601/2048) ≤ (2892631889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((9246780457/10000000000) ≤ Real.cos (3017/512) ∧ Real.cos (3017/512) ≤ (4623390229/5000000000)) ∧ ((-1903749667/5000000000) ≤ Real.sin (3017/512) ∧ Real.sin (3017/512) ≤ (-3807499333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((-831107633/5000000000) ≤ Real.cos (3559/2048) ∧ Real.cos (3559/2048) ≤ (-332443053/2000000000)) ∧ ((4930442181/5000000000) ≤ Real.sin (3559/2048) ∧ Real.sin (3559/2048) ≤ (9860884363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((95201117/200000000) ≤ Real.cos (10667/2048) ∧ Real.cos (10667/2048) ≤ (4760055851/10000000000)) ∧ ((-1099302821/1250000000) ≤ Real.sin (10667/2048) ∧ Real.sin (10667/2048) ≤ (-8794422567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((-250327219/2000000000) ≤ Real.cos (1737/1024) ∧ Real.cos (1737/1024) ≤ (-625818047/5000000000)) ∧ ((198427223/200000000) ≤ Real.sin (1737/1024) ∧ Real.sin (1737/1024) ≤ (9921361151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((-9704654757/10000000000) ≤ Real.cos (5935/2048) ∧ Real.cos (5935/2048) ≤ (-2426163689/2500000000)) ∧ ((96496019/400000000) ≤ Real.sin (5935/2048) ∧ Real.sin (5935/2048) ≤ (603100119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((-6514236241/10000000000) ≤ Real.cos (4099/1024) ∧ Real.cos (4099/1024) ≤ (-81427953/125000000)) ∧ ((-7587142163/10000000000) ≤ Real.sin (4099/1024) ∧ Real.sin (4099/1024) ≤ (-3793571081/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((4770462263/5000000000) ≤ Real.cos (12245/2048) ∧ Real.cos (12245/2048) ≤ (9540924527/10000000000)) ∧ ((-599024513/2000000000) ≤ Real.sin (12245/2048) ∧ Real.sin (12245/2048) ≤ (-748780641/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((8326536151/10000000000) ≤ Real.cos (601/1024) ∧ Real.cos (601/1024) ≤ (1040817019/1250000000)) ∧ ((1384485367/2500000000) ≤ Real.sin (601/1024) ∧ Real.sin (601/1024) ≤ (5537941469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((145956661/1000000000) ≤ Real.cos (2917/2048) ∧ Real.cos (2917/2048) ≤ (1459566611/10000000000)) ∧ ((197858197/200000000) ≤ Real.sin (2917/2048) ∧ Real.sin (2917/2048) ≤ (9892909851/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((-1498162309/2500000000) ≤ Real.cos (4533/2048) ∧ Real.cos (4533/2048) ≤ (-1198529847/2000000000)) ∧ ((40027539/50000000) ≤ Real.sin (4533/2048) ∧ Real.sin (4533/2048) ≤ (8005507801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp206 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 37 64 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 36 64 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt208 : ((-4917751289/5000000000) ≤ Real.cos (3031/1024) ∧ Real.cos (3031/1024) ≤ (-9835502577/10000000000)) ∧ ((1806346879/10000000000) ≤ Real.sin (3031/1024) ∧ Real.sin (3031/1024) ≤ (2822417/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp209 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 37 64 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((19:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (200125/1048576) :=
  rpow_hi 19 (by norm_num) (9/16) 36 64 (200125/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (56831/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (56831/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19696123709226378527/2048000000000000000) := imul_nn (4921691555559278907/512000000000000000) (19696123709226378527/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (872683/262144) (874005/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (661/262144) (by norm_num) hx2
  have hc2r : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815344079/10000000000) := cos_encl2 _ (6823/2048) (isub (-9824897049/10000000000) (-9815344079/10000000000) (imul_py (-4910068087/5000000000) (-4910052477/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-38087/80000000) (38087/80000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1863333417/10000000000) := sin_encl2 _ (6823/2048) (iadd (-1912862661/10000000000) (-1863333417/10000000000) (imul_py (-1888101041/10000000000) (-1888095037/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1238081/500000000) (1238081/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9815344079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1863333417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6725155293/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-167058229/250000000) := imul_px (-6725155293/10000000000) (-167058229/250000000) hp2 hc2 (by norm_num)
  have hi2 : (-654678537/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-39642673/312500000) := imul_px (-654678537/5000000000) (-39642673/312500000) hp2 hs2 (by norm_num)
  have hS2 : (3274844707/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (82941771/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-654678537/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-39642673/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62435234977347882169/4096000000000000000) := imul_nn (7800696555681297389/512000000000000000) (62435234977347882169/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2798747/1048576) (2806629/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (3941/1048576) (by norm_num) hx3
  have hc3r : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2226083753/2500000000) := cos_encl2 _ (2737/1024) (isub (-446917823/500000000) (-2226083753/2500000000) (imul_py (-4460688621/5000000000) (-892131423/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8489609/5000000000) (8489609/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4551165613/10000000000) := sin_encl2 _ (2737/1024) (iadd (89681459/200000000) (4551165613/10000000000) (imul_nn (4517603327/10000000000) (1129408809/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-33530377/10000000000) (33530377/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2226083753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4551165613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-490153509/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4841146119/10000000000) := imul_px (-490153509/1000000000) (-4841146119/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (487583909/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (499145409/2000000000) := imul_nn (487583909/2000000000) (499145409/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1626690383/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1523475279/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1128562471/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1227161509/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939224741842752409/204800000000000000) := imul_nn (9843383111125161279/512000000000000000) (3939224741842752409/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (394053/1048576) (403643/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (779/2048) (4795/1048576) (by norm_num) hx4
  have hc4r : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9302246717/10000000000) := cos_encl2 _ (779/2048) (isub (9268194707/10000000000) (9302246717/10000000000) (imul_nn (928517217/1000000000) (4642634627/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16977463/10000000000) (16977463/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (375511097/1000000000) := sin_encl2 _ (779/2048) (iadd (3670151523/10000000000) (375511097/1000000000) (imul_nn (3712611837/10000000000) (116020333/312500000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21230157/5000000000) (21230157/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9302246717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (375511097/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (214787937/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (272405853/625000000) := imul_nn (214787937/500000000) (272405853/625000000) hp4 hc4 (by norm_num)
  have hi4 : (850547813/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1759427353/10000000000) := imul_nn (850547813/5000000000) (1759427353/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2669068357/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2835018369/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2829658097/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1493294431/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9146596600159291669/409600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (9146596600159291669/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (909683/262144) (912525/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3559/1024) (1421/262144) (by norm_num) hx5
  have hc5r : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714749643/5000000000) := cos_encl2 _ (3559/1024) (isub (-4732589039/5000000000) (-4714749643/5000000000) (imul_py (-9447408083/10000000000) (-9447269281/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3553999/2000000000) (3553999/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1613461459/5000000000) := sin_encl2 _ (3559/1024) (iadd (-1664696963/5000000000) (-1613461459/5000000000) (imul_py (-409772813/1250000000) (-163906717/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25605711/5000000000) (25605711/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714749643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1613461459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3925361971/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-965425087/2500000000) := imul_px (-3925361971/10000000000) (-965425087/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1380753347/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1321534577/10000000000) := imul_px (-1380753347/10000000000) (-1321534577/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-628146807/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1026681979/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5795619/40000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (333010857/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20365496479150034659/819200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (20365496479150034659/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (393931/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6149/1024) (395/65536) (by norm_num) hx6
  have hc6r : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9631789903/10000000000) := cos_encl2 _ (6149/1024) (isub (9598498821/10000000000) (9631789903/10000000000) (imul_nn (9615057037/10000000000) (9615231687/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2069777/1250000000) (2069777/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268923551/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1402595839/5000000000) (-268923551/1000000000) (imul_py (-549447709/2000000000) (-2747188643/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57953133/10000000000) (57953133/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9631789903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-268923551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (888203277/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (903848629/2500000000) := imul_nn (888203277/2500000000) (903848629/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-210591691/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-995400567/10000000000) := imul_px (-210591691/2000000000) (-995400567/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1148259747/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2588712537/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (79189259/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (334826859/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27647004920253282381/1024000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (27647004920253282381/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (971733/524288) (978475/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3809/2048) (3371/524288) (by norm_num) hx7
  have hc7r : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2788892163/10000000000) := cos_encl2 _ (3809/2048) (isub (-116488369/400000000) (-2788892163/10000000000) (imul_py (-712645039/2500000000) (-178157577/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61629069/10000000000) (61629069/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801715473/5000000000) := sin_encl2 _ (3809/2048) (iadd (9566576223/10000000000) (4801715473/5000000000) (imul_nn (239622613/250000000) (9585102649/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18328297/10000000000) (18328297/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2788892163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4801715473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-10047541/100000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-947689827/10000000000) := imul_px (-10047541/100000000) (-947689827/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3250805853/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1656660951/5000000000) := imul_nn (3250805853/10000000000) (1656660951/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (645882697/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (164102271/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (911688037/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (199148781/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118176742255257396137/4096000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (118176742255257396137/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3884785/1048576) (3899663/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3801/1024) (7439/1048576) (by norm_num) hx8
  have hc8r : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2094690077/2500000000) := cos_encl2 _ (3801/1024) (isub (-8455577653/10000000000) (-2094690077/2500000000) (imul_py (-2104318723/2500000000) (-8417063069/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-38302761/10000000000) (38302761/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5339174911/10000000000) := sin_encl2 _ (3801/1024) (iadd (-682342691/1250000000) (-5339174911/10000000000) (imul_py (-2699513077/5000000000) (-1079778057/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29857687/5000000000) (29857687/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2094690077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5339174911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2711852849/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-660977767/2500000000) := imul_px (-2711852849/10000000000) (-660977767/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1750714661/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-210596543/1250000000) := imul_px (-1750714661/10000000000) (-210596543/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-284017491/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-501444179/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1896037487/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (574550819/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124870469954645355241/4096000000000000000) := imul_nn (7800696555684592021/256000000000000000) (124870469954645355241/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399515/262144) (1403429/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10949/2048) (1957/262144) (by norm_num) hx9
  have hc9r : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (747785509/1250000000) := cos_encl2 _ (10949/2048) (isub (2930905013/5000000000) (747785509/1250000000) (imul_nn (740245567/1250000000) (2961064781/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-6015451/1000000000) (6015451/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8013379547/10000000000) := sin_encl2 _ (10949/2048) (iadd (-506376611/625000000) (-8013379547/10000000000) (imul_py (-8057814931/10000000000) (-1007198799/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8842169/2000000000) (8842169/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (747785509/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8013379547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1732707003/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (17989367/100000000) := imul_nn (1732707003/10000000000) (17989367/100000000) hp9 hc9 (by norm_num)
  have hi9 : (-1218182833/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-592173697/2500000000) := imul_px (-1218182833/5000000000) (-592173697/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (78154887/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (398024171/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-540328179/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-8811439/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65429106709997660739/2048000000000000000) := imul_nn (3269901090559515511/102400000000000000) (65429106709997660739/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135449/262144) (139495/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (537/1024) (2023/262144) (by norm_num) hx10
  have hc10r : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (543425929/625000000) := cos_encl2 _ (537/1024) (isub (8617276831/10000000000) (543425929/625000000) (imul_nn (8655916969/10000000000) (4328087363/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-19320069/5000000000) (19320069/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536929889/5000000000) := sin_encl2 _ (537/1024) (iadd (988021797/2000000000) (2536929889/5000000000) (imul_nn (5006909833/10000000000) (500705893/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-4175053/625000000) (4175053/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (543425929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2536929889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1201302367/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2468229587/10000000000) := imul_nn (1201302367/5000000000) (2468229587/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1377364273/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (90020971/625000000) := imul_nn (1377364273/10000000000) (90020971/625000000) hp10 hs10 (by norm_num)
  have hS10 : (1357612141/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3264277929/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (418518047/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (171230503/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136274786248454915553/4096000000000000000) := imul_nn (17026255384498180117/512000000000000000) (136274786248454915553/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (963689/524288) (972183/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/2048) (4247/524288) (by norm_num) hx11
  have hc11r : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1320614817/5000000000) := cos_encl2 _ (3781/2048) (isub (-349653019/1250000000) (-1320614817/5000000000) (imul_py (-1359635751/5000000000) (-679795571/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-1559053/200000000) (1559053/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4822602943/5000000000) := sin_encl2 _ (3781/2048) (iadd (600052199/625000000) (4822602943/5000000000) (imul_nn (962286267/1000000000) (12028973/12500000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11013743/5000000000) (11013743/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1320614817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4822602943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-4710813/62500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-349243533/5000000000) := imul_px (-4710813/62500000) (-349243533/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2538991353/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2598962901/10000000000) := imul_nn (2538991353/10000000000) (2598962901/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (980747101/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2565790863/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3376027447/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (158752277/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141219729814152578083/4096000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (141219729814152578083/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (99775/32768) (100321/32768) hx12r (by norm_num)
  have hd12 := dtrig _ (6253/2048) (273/32768) (by norm_num) hx12
  have hc12r : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244160079/1250000000) := cos_encl2 _ (6253/2048) (isub (-1246041489/1250000000) (-1244160079/1250000000) (imul_py (-4980489561/5000000000) (-4980316711/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-735279/1000000000) (735279/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30173067/312500000) := sin_encl2 _ (6253/2048) (iadd (31981269/400000000) (30173067/312500000) (imul_nn (882519619/10000000000) (3530201/40000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41493947/5000000000) (41493947/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1244160079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30173067/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1280605791/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1254086831/5000000000) := imul_px (-1280605791/5000000000) (-1254086831/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (50369433/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (248080371/10000000000) := imul_nn (50369433/2500000000) (248080371/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-29985869/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (57617201/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3577505179/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4118054/9765625) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14576863693394735933/409600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (14576863693394735933/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (544607/131072) (546849/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8527/2048) (1121/131072) (by norm_num) hx13
  have hc13r : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642950981/1250000000) := cos_encl2 _ (8527/2048) (isub (-5289729703/10000000000) (-642950981/1250000000) (imul_py (-5216764173/10000000000) (-2608286689/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-7296553/1000000000) (7296553/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697301131/2000000000) := sin_encl2 _ (8527/2048) (iadd (-1715210193/2000000000) (-1697301131/2000000000) (imul_py (-8531434321/10000000000) (-8531122299/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11154161/2500000000) (11154161/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-642950981/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697301131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1300906149/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-309968207/2500000000) := imul_px (-1300906149/10000000000) (-309968207/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-263639119/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1022841173/5000000000) := imul_px (-263639119/1250000000) (-1022841173/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1900623529/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1182255627/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1468392227/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (43424099/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18747533387426941789/512000000000000000) := imul_nn (468465664223161979/12800000000000000) (18747533387426941789/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1363369/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10633/2048) (2345/262144) (by norm_num) hx14
  have hc14r : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (469277169/1000000000) := cos_encl2 _ (10633/2048) (isub (4533854629/10000000000) (469277169/1000000000) (imul_nn (2306610433/5000000000) (4613405453/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-79366237/10000000000) (79366237/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2207651841/2500000000) := sin_encl2 _ (10633/2048) (iadd (-1782700093/2000000000) (-2207651841/2500000000) (imul_py (-8872231407/10000000000) (-4435938211/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-20634529/5000000000) (20634529/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (469277169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2207651841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (65554797/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1108258017/10000000000) := imul_nn (65554797/625000000) (1108258017/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-421007413/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2042901577/10000000000) := imul_px (-421007413/2000000000) (-2042901577/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-851746777/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7399761/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-318322419/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (128303373/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (601176566323791029/16000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (601176566323791029/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6457233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12593/2048) (9617/1048576) (by norm_num) hx15
  have hc15r : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480570959/2500000000) := cos_encl2 _ (12593/2048) (isub (9897313771/10000000000) (2480570959/2500000000) (imul_nn (1981918081/2000000000) (4955003601/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-6138317/5000000000) (6138317/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436757/19531250) := sin_encl2 _ (12593/2048) (iadd (-1429454867/10000000000) (-2436757/19531250) (imul_py (-10708523/80000000) (-334627269/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22722373/2500000000) (22722373/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2480570959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2436757/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1101853809/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2256508957/10000000000) := imul_nn (1101853809/5000000000) (2256508957/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-325084201/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-277791413/10000000000) := imul_px (-325084201/10000000000) (-277791413/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1351960841/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2182511347/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-961729039/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-3737201/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39392247418414964439/1024000000000000000) := imul_nn (19686766222256897621/512000000000000000) (39392247418414964439/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (394053/524288) (403643/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (779/1024) (4795/524288) (by norm_num) hx16
  have hc16r : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1826575287/2500000000) := cos_encl2 _ (779/1024) (isub (448742873/625000000) (1826575287/2500000000) (imul_nn (7242942093/10000000000) (7243245023/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-504449/80000000) (504449/80000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (435052313/625000000) := sin_encl2 _ (779/1024) (iadd (1365611807/2000000000) (435052313/625000000) (imul_nn (6894303847/10000000000) (1723648049/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-16561203/2500000000) (16561203/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1826575287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (435052313/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (771217541/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (801982193/5000000000) := imul_nn (771217541/5000000000) (801982193/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1466853073/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1528124071/10000000000) := imul_nn (1466853073/10000000000) (1528124071/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2894395923/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3786475733/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (252562017/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1378636031/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161014347556109675241/4096000000000000000) := imul_nn (10058615674732243619/256000000000000000) (161014347556109675241/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (834711/524288) (844649/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (205/128) (4969/524288) (by norm_num) hx17
  have hc17r : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-212868079/10000000000) := cos_encl2 _ (205/128) (isub (-804689/20000000) (-212868079/10000000000) (imul_py (-153806599/5000000000) (-307599381/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47365651/5000000000) (47365651/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998183027/10000000000) := sin_encl2 _ (205/128) (iadd (9757718/9765625) (9998183027/10000000000) (imul_nn (624676167/625000000) (9995267587/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-36443/125000000) (36443/125000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-212868079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9998183027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-21361743/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-22108819/5000000000) := imul_px (-21361743/2500000000) (-22108819/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (518887529/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2123340731/10000000000) := imul_nn (518887529/2500000000) (2123340731/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2808948951/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (748451619/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (51613483/200000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1750988381/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-16957107/100000000) (-1250860079/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (4473651563/1250000000) (24294536299/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-363149631/2500000000) (-375849923/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (408011291/125000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (46586512673/10000000000) := iadd (408011291/125000000) (46586512673/10000000000) (iadd (8523375451/2500000000) (47338212519/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7790992979/2000000000) (51922917431/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1586833221/10000000000) (-1149206457/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (8821087993/2500000000) (36096792427/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (160295157/400000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (455634967/250000000) := isub (160295157/400000000) (455634967/250000000) (isub (5013021419/1250000000) (13377437663/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (9845333/5000000000) (483977/125000000) hM hr17 (by norm_num)
  have u2 := imul_nn (3598008691/1250000000) (29460834249/10000000000) hT hi17 (by norm_num)
  have hY := iadd (14401880097/5000000000) (29499552409/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-296388969/2500000000) (-306608729/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-962138769/10000000000) (-924268411/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-52257493/2000000000) (348921311/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-481900482327/2500000000) (-962847523689/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (406293869/312500000) (7587757111/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (170299373/200000000) (16470774809/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1349253259/5000000000) (3222278747/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (350421099/312500000) (4923263389/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-64835087/5000000000) (-3593071/625000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-204647784483/5000000000) (-49960957237/1250000000) hw hi17 (by norm_num)
  have hZI := isub (199778993861/5000000000) (40923807983/1000000000) g3 g4 (by norm_num)
  have hPR2 : (1794609509/1000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (32281167153/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1158307171/2000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (2545263929/1250000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1794609509/1000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1158307171/2000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (35/64) (71/128) (56831/4096) (1781511/8388608) (1794609509/1000000000) (1158307171/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (56831/4096) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56831/4096) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19696123709174662317/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (19696123709174662317/2048000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3496017/1048576) (3500975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6833/2048) (2479/1048576) (by norm_num) hx2
  have hc2r : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961239081/2000000000) := cos_encl2 _ (6833/2048) (isub (-490768849/500000000) (-1961239081/2000000000) (imul_py (-4905399951/5000000000) (-9810772483/10000000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-2288539/5000000000) (2288539/5000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956414263/5000000000) := sin_encl2 _ (6833/2048) (iadd (-979611257/5000000000) (-956414263/5000000000) (imul_py (-968014113/5000000000) (-968011407/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-1449643/625000000) (1449643/625000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961239081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-956414263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6718638793/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3338050351/5000000000) := imul_px (-6718638793/10000000000) (-3338050351/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-167636307/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1302262023/10000000000) := imul_px (-167636307/1250000000) (-1302262023/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3281361207/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1661949649/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-167636307/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1302262023/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31217617488622196459/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (31217617488622196459/2048000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1403257/524288) (1407111/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5489/2048) (1927/524288) (by norm_num) hx3
  have hc3r : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8937801537/10000000000) := cos_encl2 _ (5489/2048) (isub (-1121323699/1250000000) (-8937801537/10000000000) (imul_py (-4477112903/5000000000) (-8954165323/10000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-8181893/5000000000) (8181893/5000000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4485083437/10000000000) := sin_encl2 _ (5489/2048) (iadd (4419231549/10000000000) (4485083437/10000000000) (imul_nn (556517807/1250000000) (445217253/1000000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-32910907/10000000000) (32910907/10000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8937801537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4485083437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4919210803/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-242967067/500000000) := imul_px (-4919210803/10000000000) (-242967067/500000000) hp3 hc3 (by norm_num)
  have hi3 : (2402666301/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2459489499/10000000000) := imul_nn (2402666301/10000000000) (2459489499/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-409462399/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-767721021/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (212315169/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (289306869/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39392247418375751049/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (39392247418375751049/2048000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (100909/262144) (103379/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (399/1024) (1235/262144) (by norm_num) hx4
  have hc4r : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4634161279/5000000000) := cos_encl2 _ (399/1024) (isub (4616214019/5000000000) (4634161279/5000000000) (imul_nn (9250323969/10000000000) (9250426627/10000000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-17895931/10000000000) (17895931/10000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3842212441/10000000000) := sin_encl2 _ (399/1024) (iadd (234688123/625000000) (3842212441/10000000000) (imul_nn (1899295063/5000000000) (3798632283/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-21790079/5000000000) (21790079/5000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4634161279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3842212441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (106979527/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2171299377/5000000000) := imul_nn (106979527/250000000) (2171299377/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (870213531/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1800238053/10000000000) := imul_nn (870213531/5000000000) (1800238053/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (660332871/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (350894589/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2802002907/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2957465529/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91465966001489313777/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (91465966001489313777/4096000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3650093/1048576) (3661267/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1785/512) (5587/1048576) (by norm_num) hx5
  have hc5r : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393508769/10000000000) := cos_encl2 _ (1785/512) (isub (-4714827641/5000000000) (-9393508769/10000000000) (imul_py (-1176456103/1250000000) (-9411515227/10000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-9003229/5000000000) (9003229/5000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832320581/2500000000) := sin_encl2 _ (1785/512) (iadd (-1714812093/5000000000) (-832320581/2500000000) (imul_py (-3379477241/10000000000) (-3379429269/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-10029389/2000000000) (10029389/2000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9393508769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-832320581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-782126019/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-240435063/625000000) := imul_px (-782126019/2000000000) (-240435063/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-355580113/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-170431779/1250000000) := imul_px (-355580113/2500000000) (-170431779/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1269298611/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-129975537/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (275936491/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1594011297/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101827482395646513551/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (101827482395646513551/4096000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6302641/1048576) (6315087/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6161/1024) (6223/1048576) (by norm_num) hx6
  have hc6r : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9662399193/10000000000) := cos_encl2 _ (6161/1024) (isub (2407740197/2500000000) (9662399193/10000000000) (imul_nn (1205824381/1250000000) (9646764933/10000000000) pt52.1 hd6.1 (by norm_num)) (imul_nx (-781713/500000000) (781713/500000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1288538397/5000000000) := sin_encl2 _ (6161/1024) (iadd (-672906199/2500000000) (-1288538397/5000000000) (imul_py (-329296749/1250000000) (-1317163799/5000000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-14312701/2500000000) (14312701/2500000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9662399193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1288538397/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (712965733/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3626884037/10000000000) := imul_nn (712965733/2000000000) (3626884037/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1010329921/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-953885851/10000000000) := imul_px (-1010329921/10000000000) (-953885851/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1147765027/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2587079741/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (184676267/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (320062723/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110588019680909412949/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (110588019680909412949/4096000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (61145/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3835/2048) (215/32768) (by norm_num) hx7
  have hc7r : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1454660523/5000000000) := cos_encl2 _ (3835/2048) (isub (-3034681077/10000000000) (-1454660523/5000000000) (imul_py (-2972033049/10000000000) (-1485984537/5000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-15662007/2500000000) (15662007/2500000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (597977659/625000000) := sin_encl2 _ (3835/2048) (iadd (9528436339/10000000000) (597977659/625000000) (imul_nn (4773968339/5000000000) (1909628441/2000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-19500339/10000000000) (19500339/10000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1454660523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (597977659/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1047008651/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-988612609/10000000000) := imul_px (-1047008651/10000000000) (-988612609/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (809461397/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (825243597/2500000000) := imul_nn (809461397/2500000000) (825243597/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1248521403/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (399616783/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1803599061/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1970549917/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118176742255153622731/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (118176742255153622731/4096000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3899653/1048576) (3914491/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7631/2048) (7419/1048576) (by norm_num) hx8
  have hc8r : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300734551/10000000000) := cos_encl2 _ (7631/2048) (isub (-2094755441/2500000000) (-8300734551/10000000000) (imul_py (-8339982533/10000000000) (-4169886891/5000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-39039231/10000000000) (39039231/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5458524759/10000000000) := sin_encl2 _ (7631/2048) (iadd (-1394169697/2500000000) (-5458524759/10000000000) (imul_py (-1379417707/2500000000) (-5517532719/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-1475199/250000000) (1475199/250000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300734551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5458524759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1343650013/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2619290103/10000000000) := imul_px (-1343650013/5000000000) (-2619290103/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-89426961/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-430608273/2500000000) := imul_px (-89426961/500000000) (-430608273/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1438778623/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1020822971/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (909329451/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1109333371/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31217617488635381251/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (31217617488635381251/1024000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1403257/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5489/1024) (1927/262144) (by norm_num) hx9
  have hc9r : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (380890123/625000000) := cos_encl2 _ (5489/1024) (isub (597685887/1000000000) (380890123/625000000) (imul_nn (6035468883/10000000000) (1207126391/2000000000) pt55.1 hd9.1 (by norm_num)) (imul_nx (-58610013/10000000000) (58610013/10000000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7928568753/10000000000) := sin_encl2 _ (5489/1024) (iadd (-8017519089/10000000000) (-7928568753/10000000000) (imul_py (-7973151631/10000000000) (-7972936211/10000000000) pt55.2 hd9.1 (by norm_num)) (imul_px (-22183729/5000000000) (22183729/5000000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (380890123/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7928568753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (110419661/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (366520727/2000000000) := imul_nn (110419661/625000000) (366520727/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1205476801/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1171812677/5000000000) := imul_px (-1205476801/5000000000) (-1171812677/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (327935953/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (101472583/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5922947/100000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-31239653/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13085821341989143441/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (13085821341989143441/409600000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (34857/65536) (35863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1105/2048) (503/65536) (by norm_num) hx10
  have hc10r : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (269338337/312500000) := cos_encl2 _ (1105/2048) (isub (2134927901/2500000000) (269338337/312500000) (imul_nn (2144785711/2500000000) (1072424443/1250000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-985781/250000000) (985781/250000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601677369/5000000000) := sin_encl2 _ (1105/2048) (iadd (126787669/250000000) (2601677369/5000000000) (imul_nn (321084693/625000000) (513750641/1000000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-8231041/1250000000) (8231041/1250000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (269338337/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2601677369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2380978577/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2446658567/10000000000) := imul_nn (2380978577/10000000000) (2446658567/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (706999809/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (738547877/5000000000) := imul_nn (706999809/5000000000) (738547877/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (270891453/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3258439231/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (410852459/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (676068571/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68137393124175485827/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (68137393124175485827/2048000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1944355/1048576) (1961181/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1907/1024) (8413/1048576) (by norm_num) hx11
  have hc11r : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2797032539/10000000000) := cos_encl2 _ (1907/1024) (isub (-2950820491/10000000000) (-2797032539/10000000000) (imul_py (-2873972767/10000000000) (-2873880263/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-19211931/2500000000) (19211931/2500000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9601173303/10000000000) := sin_encl2 _ (1907/1024) (iadd (9554747743/10000000000) (9601173303/10000000000) (imul_nn (478890319/500000000) (4789057333/5000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-23058637/10000000000) (23058637/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2797032539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9601173303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-795117603/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-184922491/2500000000) := imul_px (-795117603/10000000000) (-184922491/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2526803287/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1293549019/5000000000) := imul_nn (2526803287/10000000000) (1293549019/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1913796927/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2518749267/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (669701641/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (196961759/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141219729814048577353/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (141219729814048577353/4096000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802565/262144) (806907/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6287/2048) (2171/262144) (by norm_num) hx12
  have hc12r : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9967976907/10000000000) := cos_encl2 _ (6287/2048) (isub (-9980196063/10000000000) (-9967976907/10000000000) (imul_py (-9974257511/10000000000) (-9973915459/10000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-742319/1250000000) (742319/1250000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (99959037/1250000000) := sin_encl2 _ (6287/2048) (iadd (158609983/2500000000) (99959037/1250000000) (imul_nn (358521909/5000000000) (71706841/1000000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-41301943/5000000000) (41301943/5000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9967976907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (99959037/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-320532487/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-502375409/2000000000) := imul_px (-320532487/1250000000) (-502375409/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (3996887/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (205463659/10000000000) := imul_nn (3996887/250000000) (205463659/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-650462969/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3436111/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (701676737/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4144698839/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145768636933843301769/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (145768636933843301769/4096000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1093695/262144) (1098177/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4281/1024) (2241/262144) (by norm_num) hx13
  have hc13r : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15613559/31250000) := cos_encl2 _ (4281/1024) (isub (-5143893047/10000000000) (-15613559/31250000) (imul_py (-2535104299/5000000000) (-5070023329/10000000000) pt59.1 hd13.1 (by norm_num)) (imul_nx (-73684449/10000000000) (73684449/10000000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715135801/2000000000) := sin_encl2 _ (4281/1024) (iadd (-8662681717/10000000000) (-1715135801/2000000000) (imul_py (-8619337839/10000000000) (-8619022883/10000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-21671939/5000000000) (21671939/5000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-15613559/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1715135801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1265040459/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1204373467/10000000000) := imul_px (-1265040459/10000000000) (-1204373467/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2130418101/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2067177689/10000000000) := imul_px (-2130418101/10000000000) (-2067177689/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-478875857/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-239500249/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (86122849/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (41550423/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1874753338741392749/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (1874753338741392749/51200000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2726411/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2667/512) (4597/524288) (by norm_num) hx14
  have hc14r : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2420719631/5000000000) := cos_encl2 _ (2667/512) (isub (4687076467/10000000000) (2420719631/5000000000) (imul_nn (2382083147/5000000000) (952869887/2000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-77089827/10000000000) (77089827/10000000000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749985103/10000000000) := sin_encl2 _ (2667/512) (iadd (-8833871479/10000000000) (-8749985103/10000000000) (imul_py (-4396048637/5000000000) (-2197939827/2500000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-8354841/2000000000) (8354841/2000000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2420719631/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749985103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1084323593/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (285841941/2500000000) := imul_nn (1084323593/10000000000) (285841941/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1043115831/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-25303127/125000000) := imul_px (-1043115831/5000000000) (-25303127/125000000) hp14 hs14 (by norm_num)
  have hS14 : (-166235967/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-54133481/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-354133039/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (5327099/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153901200978786332201/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (153901200978786332201/4096000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3228325/524288) (3237723/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12629/2048) (4699/524288) (by norm_num) hx15
  have hc15r : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9942438461/10000000000) := cos_encl2 _ (12629/2048) (isub (396846861/400000000) (9942438461/10000000000) (imul_nn (310362673/312500000) (198640089/200000000) pt61.1 hd15.1 (by norm_num)) (imul_nx (-10434011/10000000000) (10434011/10000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-21502091/200000000) := sin_encl2 _ (12629/2048) (iadd (-626592549/5000000000) (-21502091/200000000) (imul_py (-291042051/2500000000) (-291030361/2500000000) pt61.2 hd15.1 (by norm_num)) (imul_px (-44508447/5000000000) (44508447/5000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9942438461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-21502091/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2209019717/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (282636561/1250000000) := imul_nn (2209019717/10000000000) (282636561/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-284997229/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-59844927/2500000000) := imul_px (-284997229/10000000000) (-59844927/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (688919941/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2206959007/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-993263307/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-93054359/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78784494836777814851/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (78784494836777814851/2048000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (403415/524288) (413225/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1595/2048) (4905/524288) (by norm_num) hx16
  have hc16r : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (448951599/625000000) := cos_encl2 _ (1595/2048) (isub (3525740713/5000000000) (448951599/625000000) (imul_nn (3558598881/5000000000) (55605541/78125000) pt62.1 hd16.1 (by norm_num)) (imul_px (-4107271/625000000) (4107271/625000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3545453757/5000000000) := sin_encl2 _ (1595/2048) (iadd (1739355937/2500000000) (3545453757/5000000000) (imul_nn (7024011927/10000000000) (1404863867/2000000000) pt62.2 hd16.1 (by norm_num)) (imul_px (-66588179/10000000000) (66588179/10000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (448951599/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3545453757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1514850289/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1576945403/10000000000) := imul_nn (1514850289/10000000000) (1576945403/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1494644137/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (311335733/2000000000) := imul_nn (1494644137/10000000000) (311335733/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2892690171/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (378390441/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (50138083/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1370569947/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40253586889001347589/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (40253586889001347589/1024000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (422321/262144) (427343/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3319/2048) (2511/262144) (by norm_num) hx17
  have hc17r : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80438879/2000000000) := cos_encl2 _ (3319/2048) (isub (-593553741/10000000000) (-80438879/2000000000) (imul_py (-497885489/10000000000) (-497862647/10000000000) pt63.1 hd17.1 (by norm_num)) (imul_px (-23917063/2500000000) (23917063/2500000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992366911/10000000000) := sin_encl2 _ (3319/2048) (iadd (9982370523/10000000000) (9992366911/10000000000) (imul_nn (4993569811/5000000000) (2496899453/2500000000) pt63.2 hd17.1 (by norm_num)) (imul_nx (-4769099/10000000000) (4769099/10000000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-80438879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992366911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-31513647/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-41772553/5000000000) := imul_px (-31513647/2500000000) (-41772553/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2073569951/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2122105547/10000000000) := imul_nn (2073569951/10000000000) (2122105547/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2766635583/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (462544913/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2574950781/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1746337747/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (20532839671617934393/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4108518935262775937/102400000000000000) := imul_nn (20532839671617934393/512000000000000000) (4108518935262775937/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2520773/1048576) (2540859/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4943/2048) (10043/1048576) (by norm_num) hx18
  have hc18r : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1480174377/2000000000) := cos_encl2 _ (4943/2048) (isub (-1505734681/2000000000) (-1480174377/2000000000) (imul_py (-3732471921/5000000000) (-933075181/1250000000) pt64.1 hd18.1 (by norm_num)) (imul_px (-63729563/10000000000) (63729563/10000000000) pt64.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3362707263/5000000000) := sin_encl2 _ (4943/2048) (iadd (3291057291/5000000000) (3362707263/5000000000) (imul_nn (6653611957/10000000000) (6653917151/10000000000) pt64.2 hd18.1 (by norm_num)) (imul_nx (-571979/80000000) (571979/80000000) pt64.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1480174377/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3362707263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-96854921/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1489356333/10000000000) := imul_px (-96854921/625000000) (-1489356333/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (662294537/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (55373537/400000000) := imul_nn (662294537/5000000000) (55373537/400000000) hp18 hs18 (by norm_num)
  have hS18 : (1216956847/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2211002971/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (779907971/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4877013919/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-500930361/5000000000) (-108385219/2000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (13526290863/2500000000) (13539905147/2000000000) hT hI18 (by norm_num)
  have e3 := icmul (-871694289/312500000) (-13404206997/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (12604542741/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (20174592823/5000000000) := iadd (12604542741/5000000000) (20174592823/5000000000) (iadd (5310330273/1000000000) (1678939991/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16884979143/10000000000) (3069170091/1000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-2209896933/10000000000) (-1736513841/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (5960650833/2500000000) (498361833/200000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-3148299333/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (9058994511/10000000000) := isub (-3148299333/5000000000) (9058994511/10000000000) (isub (2327686623/1250000000) (32901597843/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (10362953/156250000) (351099089/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (3675670003/2000000000) (2402060369/1250000000) hT hi18 (by norm_num)
  have hY := iadd (19041579007/10000000000) (1991868113/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2151162929/1000000000) (-20664455507/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-627278349/10000000000) (-73732009/1250000000) hM hi18 (by norm_num)
  have hYI := isub (-10460886609/5000000000) (-10018588579/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-241178944409/1250000000) (-963761902153/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6503791809/5000000000) (3795681/2500000) hT h2s (by norm_num)
  have g1 := imul_nx (57415395699/2000000000) (149499952689/5000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (1722970313/10000000000) (2101802823/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (36099993601/1250000000) (301101708201/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1176417227/5000000000) (-1937292703/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-133549312019/5000000000) (-51063539421/2000000000) hw hi18 (by norm_num)
  have hZI := isub (252964862651/10000000000) (53032266267/2000000000) g3 g4 (by norm_num)
  have hPR2 : (16586781717/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (32222385533/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (305820221/625000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (20747479877/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16586781717/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (305820221/625000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (35/64) (71/128) (28429/2048) (1726685/8388608) (16586781717/10000000000) (305820221/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (56831/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (56831/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19696123709226378527/2048000000000000000) := imul_nn (4921691555559278907/512000000000000000) (19696123709226378527/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (872683/262144) (874005/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (661/262144) (by norm_num) hx2
  have hc2r : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815344079/10000000000) := cos_encl2 _ (6823/2048) (isub (-9824897049/10000000000) (-9815344079/10000000000) (imul_py (-4910068087/5000000000) (-4910052477/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-38087/80000000) (38087/80000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1863333417/10000000000) := sin_encl2 _ (6823/2048) (iadd (-1912862661/10000000000) (-1863333417/10000000000) (imul_py (-1888101041/10000000000) (-1888095037/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1238081/500000000) (1238081/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9815344079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1863333417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-418052237/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-830780047/1250000000) := imul_px (-418052237/625000000) (-830780047/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1302285833/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-315428621/2500000000) := imul_px (-1302285833/10000000000) (-315428621/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (206947763/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (419219953/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1302285833/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-315428621/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62435234977347882169/4096000000000000000) := imul_nn (7800696555681297389/512000000000000000) (62435234977347882169/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2798747/1048576) (2806629/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (3941/1048576) (by norm_num) hx3
  have hc3r : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2226083753/2500000000) := cos_encl2 _ (2737/1024) (isub (-446917823/500000000) (-2226083753/2500000000) (imul_py (-4460688621/5000000000) (-892131423/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8489609/5000000000) (8489609/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4551165613/10000000000) := sin_encl2 _ (2737/1024) (iadd (89681459/200000000) (4551165613/10000000000) (imul_nn (4517603327/10000000000) (1129408809/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-33530377/10000000000) (33530377/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2226083753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4551165613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1214911427/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-959954567/2000000000) := imul_px (-1214911427/2500000000) (-959954567/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (151067791/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1237199061/5000000000) := imul_nn (151067791/625000000) (1237199061/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-3096963/20000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1446013211/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1114798823/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (606341819/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939224741842752409/204800000000000000) := imul_nn (9843383111125161279/512000000000000000) (3939224741842752409/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (394053/1048576) (403643/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (779/2048) (4795/1048576) (by norm_num) hx4
  have hc4r : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9302246717/10000000000) := cos_encl2 _ (779/2048) (isub (9268194707/10000000000) (9302246717/10000000000) (imul_nn (928517217/1000000000) (4642634627/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16977463/10000000000) (16977463/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (375511097/1000000000) := sin_encl2 _ (779/2048) (iadd (3670151523/10000000000) (375511097/1000000000) (imul_nn (3712611837/10000000000) (116020333/312500000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21230157/5000000000) (21230157/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9302246717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (375511097/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2124742327/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2155772219/5000000000) := imul_nn (2124742327/5000000000) (2155772219/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (420692839/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (435118749/2500000000) := imul_nn (420692839/2500000000) (435118749/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1350501577/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2865531227/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2797570179/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1476579317/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9146596600159291669/409600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (9146596600159291669/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (909683/262144) (912525/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3559/1024) (1421/262144) (by norm_num) hx5
  have hc5r : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714749643/5000000000) := cos_encl2 _ (3559/1024) (isub (-4732589039/5000000000) (-4714749643/5000000000) (imul_py (-9447408083/10000000000) (-9447269281/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3553999/2000000000) (3553999/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1613461459/5000000000) := sin_encl2 _ (3559/1024) (iadd (-1664696963/5000000000) (-1613461459/5000000000) (imul_py (-409772813/1250000000) (-163906717/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25605711/5000000000) (25605711/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714749643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1613461459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3876314847/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1906723961/5000000000) := imul_px (-3876314847/10000000000) (-1906723961/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-136350093/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-652510919/5000000000) := imul_px (-136350093/1000000000) (-652510919/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1175311693/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-189583339/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1434069249/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (412034199/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20365496479150034659/819200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (20365496479150034659/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (393931/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6149/1024) (395/65536) (by norm_num) hx6
  have hc6r : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9631789903/10000000000) := cos_encl2 _ (6149/1024) (isub (9598498821/10000000000) (9631789903/10000000000) (imul_nn (9615057037/10000000000) (9615231687/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2069777/1250000000) (2069777/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268923551/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1402595839/5000000000) (-268923551/1000000000) (imul_py (-549447709/2000000000) (-2747188643/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57953133/10000000000) (57953133/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9631789903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-268923551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (875856747/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3565138427/10000000000) := imul_nn (875856747/2500000000) (3565138427/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1038321719/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-981563933/10000000000) := imul_px (-1038321719/10000000000) (-981563933/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (465623059/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (654305433/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (39574753/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (666572863/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27647004920253282381/1024000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (27647004920253282381/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (971733/524288) (978475/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3809/2048) (3371/524288) (by norm_num) hx7
  have hc7r : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2788892163/10000000000) := cos_encl2 _ (3809/2048) (isub (-116488369/400000000) (-2788892163/10000000000) (imul_py (-712645039/2500000000) (-178157577/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61629069/10000000000) (61629069/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801715473/5000000000) := sin_encl2 _ (3809/2048) (iadd (9566576223/10000000000) (4801715473/5000000000) (imul_nn (239622613/250000000) (9585102649/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18328297/10000000000) (18328297/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2788892163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4801715473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-494797453/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-23334791/250000000) := imul_px (-494797453/5000000000) (-23334791/250000000) hp7 hc7 (by norm_num)
  have hi7 : (640351921/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (203958267/625000000) := imul_nn (640351921/2000000000) (203958267/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1338520389/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (420957523/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (719501427/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (785981027/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118176742255257396137/4096000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (118176742255257396137/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3884785/1048576) (3899663/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3801/1024) (7439/1048576) (by norm_num) hx8
  have hc8r : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2094690077/2500000000) := cos_encl2 _ (3801/1024) (isub (-8455577653/10000000000) (-2094690077/2500000000) (imul_py (-2104318723/2500000000) (-8417063069/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-38302761/10000000000) (38302761/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5339174911/10000000000) := sin_encl2 _ (3801/1024) (iadd (-682342691/1250000000) (-5339174911/10000000000) (imul_py (-2699513077/5000000000) (-1079778057/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29857687/5000000000) (29857687/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2094690077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5339174911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2668153241/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1300653071/5000000000) := imul_px (-2668153241/10000000000) (-1300653071/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1722503121/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1657623321/10000000000) := imul_px (-1722503121/10000000000) (-1657623321/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-332408213/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-18349521/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (937502007/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1136140907/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124870469954645355241/4096000000000000000) := imul_nn (7800696555684592021/256000000000000000) (124870469954645355241/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399515/262144) (1403429/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10949/2048) (1957/262144) (by norm_num) hx9
  have hc9r : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (747785509/1250000000) := cos_encl2 _ (10949/2048) (isub (2930905013/5000000000) (747785509/1250000000) (imul_nn (740245567/1250000000) (2961064781/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-6015451/1000000000) (6015451/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8013379547/10000000000) := sin_encl2 _ (10949/2048) (iadd (-506376611/625000000) (-8013379547/10000000000) (imul_py (-8057814931/10000000000) (-1007198799/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8842169/2000000000) (8842169/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (747785509/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8013379547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (340643469/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1768320009/10000000000) := imul_nn (340643469/2000000000) (1768320009/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2394900363/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2328380991/10000000000) := imul_px (-2394900363/10000000000) (-2328380991/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (373584493/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (850843959/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-519896349/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-56099177/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65429106709997660739/2048000000000000000) := imul_nn (3269901090559515511/102400000000000000) (65429106709997660739/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135449/262144) (139495/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (537/1024) (2023/262144) (by norm_num) hx10
  have hc10r : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (543425929/625000000) := cos_encl2 _ (537/1024) (isub (8617276831/10000000000) (543425929/625000000) (imul_nn (8655916969/10000000000) (4328087363/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-19320069/5000000000) (19320069/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536929889/5000000000) := sin_encl2 _ (537/1024) (iadd (988021797/2000000000) (2536929889/5000000000) (imul_nn (5006909833/10000000000) (500705893/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-4175053/625000000) (4175053/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (543425929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2536929889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2359770583/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2424225901/10000000000) := imul_nn (2359770583/10000000000) (2424225901/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (169101041/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (707328591/5000000000) := imul_nn (169101041/1250000000) (707328591/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (683338769/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (163753493/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (832911979/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (271711601/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136274786248454915553/4096000000000000000) := imul_nn (17026255384498180117/512000000000000000) (136274786248454915553/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (963689/524288) (972183/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/2048) (4247/524288) (by norm_num) hx11
  have hc11r : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1320614817/5000000000) := cos_encl2 _ (3781/2048) (isub (-349653019/1250000000) (-1320614817/5000000000) (imul_py (-1359635751/5000000000) (-679795571/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-1559053/200000000) (1559053/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4822602943/5000000000) := sin_encl2 _ (3781/2048) (iadd (600052199/625000000) (4822602943/5000000000) (imul_nn (962286267/1000000000) (12028973/12500000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11013743/5000000000) (11013743/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1320614817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4822602943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-739741471/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-171380961/2500000000) := imul_px (-739741471/10000000000) (-171380961/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (622967553/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1275364147/5000000000) := imul_nn (622967553/2500000000) (1275364147/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (398722721/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (80923313/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3324782191/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3909286299/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141219729814152578083/4096000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (141219729814152578083/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (99775/32768) (100321/32768) hx12r (by norm_num)
  have hd12 := dtrig _ (6253/2048) (273/32768) (by norm_num) hx12
  have hc12r : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244160079/1250000000) := cos_encl2 _ (6253/2048) (isub (-1246041489/1250000000) (-1244160079/1250000000) (imul_py (-4980489561/5000000000) (-4980316711/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-735279/1000000000) (735279/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30173067/312500000) := sin_encl2 _ (6253/2048) (iadd (31981269/400000000) (30173067/312500000) (imul_nn (882519619/10000000000) (3530201/40000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41493947/5000000000) (41493947/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1244160079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30173067/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-627992369/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2459951567/10000000000) := imul_px (-627992369/2500000000) (-2459951567/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1580833/80000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (121655377/5000000000) := imul_nn (1580833/80000000) (121655377/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-518355871/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (129594449/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (880596579/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4152597053/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp89 rp90 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14576863693394735933/409600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (14576863693394735933/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (544607/131072) (546849/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8527/2048) (1121/131072) (by norm_num) hx13
  have hc13r : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642950981/1250000000) := cos_encl2 _ (8527/2048) (isub (-5289729703/10000000000) (-642950981/1250000000) (imul_py (-5216764173/10000000000) (-2608286689/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-7296553/1000000000) (7296553/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697301131/2000000000) := sin_encl2 _ (8527/2048) (iadd (-1715210193/2000000000) (-1697301131/2000000000) (imul_py (-8531434321/10000000000) (-8531122299/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11154161/2500000000) (11154161/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-642950981/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697301131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-637548627/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1215274761/10000000000) := imul_px (-637548627/5000000000) (-1215274761/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2067269907/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1002548837/5000000000) := imul_px (-2067269907/10000000000) (-1002548837/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-114781/640000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-135710039/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1455116409/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2147499379/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18747533387426941789/512000000000000000) := imul_nn (468465664223161979/12800000000000000) (18747533387426941789/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1363369/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10633/2048) (2345/262144) (by norm_num) hx14
  have hc14r : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (469277169/1000000000) := cos_encl2 _ (10633/2048) (isub (4533854629/10000000000) (469277169/1000000000) (imul_nn (2306610433/5000000000) (4613405453/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-79366237/10000000000) (79366237/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2207651841/2500000000) := sin_encl2 _ (10633/2048) (iadd (-1782700093/2000000000) (-2207651841/2500000000) (imul_py (-8872231407/10000000000) (-4435938211/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-20634529/5000000000) (20634529/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (469277169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2207651841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1027472759/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (67852659/625000000) := imul_nn (1027472759/10000000000) (67852659/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-515520249/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2001212931/10000000000) := imul_px (-515520249/2500000000) (-2001212931/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-382990183/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4721/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-606964587/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9142903/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp93 rp94 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (601176566323791029/16000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (601176566323791029/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6457233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12593/2048) (9617/1048576) (by norm_num) hx15
  have hc15r : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480570959/2500000000) := cos_encl2 _ (12593/2048) (isub (9897313771/10000000000) (2480570959/2500000000) (imul_nn (1981918081/2000000000) (4955003601/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-6138317/5000000000) (6138317/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436757/19531250) := sin_encl2 _ (12593/2048) (iadd (-1429454867/10000000000) (-2436757/19531250) (imul_py (-10708523/80000000) (-334627269/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22722373/2500000000) (22722373/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2480570959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2436757/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (431514847/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2209270339/10000000000) := imul_nn (431514847/2000000000) (2209270339/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-63655753/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-135988003/5000000000) := imul_px (-63655753/2000000000) (-135988003/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1391593869/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2209232571/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-115655419/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-62844779/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39392247418414964439/1024000000000000000) := imul_nn (19686766222256897621/512000000000000000) (39392247418414964439/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (394053/524288) (403643/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (779/1024) (4795/524288) (by norm_num) hx16
  have hc16r : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1826575287/2500000000) := cos_encl2 _ (779/1024) (isub (448742873/625000000) (1826575287/2500000000) (imul_nn (7242942093/10000000000) (7243245023/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-504449/80000000) (504449/80000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (435052313/625000000) := sin_encl2 _ (779/1024) (iadd (1365611807/2000000000) (435052313/625000000) (imul_nn (6894303847/10000000000) (1723648049/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-16561203/2500000000) (16561203/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1826575287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (435052313/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (188673019/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (313918937/2000000000) := imul_nn (188673019/1250000000) (313918937/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1401779/9765625) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (747689737/5000000000) := imul_nn (1401779/9765625) (747689737/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2900978021/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (472353407/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (63772293/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (342422479/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp97 rp98 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161014347556109675241/4096000000000000000) := imul_nn (10058615674732243619/256000000000000000) (161014347556109675241/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (834711/524288) (844649/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (205/128) (4969/524288) (by norm_num) hx17
  have hc17r : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-212868079/10000000000) := cos_encl2 _ (205/128) (isub (-804689/20000000) (-212868079/10000000000) (imul_py (-153806599/5000000000) (-307599381/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47365651/5000000000) (47365651/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998183027/10000000000) := sin_encl2 _ (205/128) (iadd (9757718/9765625) (9998183027/10000000000) (imul_nn (624676167/625000000) (9995267587/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-36443/125000000) (36443/125000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-212868079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9998183027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-10447051/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-42236/9765625) := imul_px (-10447051/1250000000) (-42236/9765625) hp17 hc17 (by norm_num)
  have hi17 : (406022791/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (519214389/2500000000) := imul_nn (406022791/2000000000) (519214389/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2817401613/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (466947199/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2540292299/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (215409217/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1663499397/10000000000) (-246522641/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (35229190369/10000000000) (11955001183/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (-177599867/1250000000) (-718012/9765625) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (8036223009/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (45852147239/10000000000) := iadd (8036223009/2500000000) (45852147239/10000000000) (iadd (8391422743/2500000000) (46587391527/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39072187799/10000000000) (51830227083/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-95924417/625000000) (-27784447/250000000) hM hI17 (by norm_num)
  have f3 := icmul (6902387447/2000000000) (8826644613/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4876987227/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (471327013/250000000) := isub (4876987227/10000000000) (471327013/250000000) (isub (40183565679/10000000000) (10673003551/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (73913/39062500) (1860881/500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (28153953393/10000000000) (5763178309/2000000000) hT hi17 (by norm_num)
  have hY := iadd (28172875121/10000000000) (5770621833/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1159602257/10000000000) (-149948359/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-924850631/10000000000) (-177634971/2000000000) hM hi17 (by norm_num)
  have hYI := isub (-135713701/5000000000) (65011439/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-963796692193/5000000000) (-240710812807/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (15168304443/10000000000) (693737793/400000000) hT h2s (by norm_num)
  have g1 := imul_nx (416426471/500000000) (4027533279/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (769834663/2500000000) (900496611/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (1425983509/1250000000) (492802989/250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-144950283/10000000000) (-65602407/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-200166844263/5000000000) (-390936304159/10000000000) hw hi17 (by norm_num)
  have hZI := isub (97697838469/2500000000) (400268086119/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8887129187/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (31862337717/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (165752563/250000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (20950892683/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8887129187/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (165752563/250000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (71/128) (9/16) (56831/4096) (1742511/8388608) (8887129187/5000000000) (165752563/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (56831/4096) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56831/4096) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (19696123709174662317/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (19696123709174662317/2048000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3496017/1048576) (3500975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6833/2048) (2479/1048576) (by norm_num) hx2
  have hc2r : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961239081/2000000000) := cos_encl2 _ (6833/2048) (isub (-490768849/500000000) (-1961239081/2000000000) (imul_py (-4905399951/5000000000) (-9810772483/10000000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-2288539/5000000000) (2288539/5000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956414263/5000000000) := sin_encl2 _ (6833/2048) (iadd (-979611257/5000000000) (-956414263/5000000000) (imul_py (-968014113/5000000000) (-968011407/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-1449643/625000000) (1449643/625000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961239081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-956414263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1336470897/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1660011389/2500000000) := imul_px (-1336470897/2000000000) (-1660011389/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1333847837/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-323807247/2500000000) := imul_px (-1333847837/10000000000) (-323807247/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (663529103/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (839988611/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1333847837/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-323807247/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3r : (31217617488622196459/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (31217617488622196459/2048000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1403257/524288) (1407111/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5489/2048) (1927/524288) (by norm_num) hx3
  have hc3r : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8937801537/10000000000) := cos_encl2 _ (5489/2048) (isub (-1121323699/1250000000) (-8937801537/10000000000) (imul_py (-4477112903/5000000000) (-8954165323/10000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-8181893/5000000000) (8181893/5000000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4485083437/10000000000) := sin_encl2 _ (5489/2048) (iadd (4419231549/10000000000) (4485083437/10000000000) (imul_nn (556517807/1250000000) (445217253/1000000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-32910907/10000000000) (32910907/10000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8937801537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4485083437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4877170361/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1204453139/2500000000) := imul_px (-4877170361/10000000000) (-1204453139/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2382132693/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (609617567/2500000000) := imul_nn (2382132693/10000000000) (609617567/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-779762423/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-22779033/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (131035607/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3572629/31250000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (39392247418375751049/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (39392247418375751049/2048000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (100909/262144) (103379/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (399/1024) (1235/262144) (by norm_num) hx4
  have hc4r : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4634161279/5000000000) := cos_encl2 _ (399/1024) (isub (4616214019/5000000000) (4634161279/5000000000) (imul_nn (9250323969/10000000000) (9250426627/10000000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-17895931/10000000000) (17895931/10000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3842212441/10000000000) := sin_encl2 _ (399/1024) (iadd (234688123/625000000) (3842212441/10000000000) (imul_nn (1899295063/5000000000) (3798632283/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-21790079/5000000000) (21790079/5000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4634161279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3842212441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4233085569/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4295820761/10000000000) := imul_nn (4233085569/10000000000) (4295820761/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (215209889/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1780846089/10000000000) := imul_nn (215209889/1250000000) (1780846089/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2673560723/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2837962649/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (43280687/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2924087369/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (91465966001489313777/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (91465966001489313777/4096000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3650093/1048576) (3661267/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1785/512) (5587/1048576) (by norm_num) hx5
  have hc5r : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393508769/10000000000) := cos_encl2 _ (1785/512) (isub (-4714827641/5000000000) (-9393508769/10000000000) (imul_py (-1176456103/1250000000) (-9411515227/10000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-9003229/5000000000) (9003229/5000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832320581/2500000000) := sin_encl2 _ (1785/512) (iadd (-1714812093/5000000000) (-832320581/2500000000) (imul_py (-3379477241/10000000000) (-3379429269/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-10029389/2000000000) (10029389/2000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9393508769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-832320581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-772353409/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-237430797/625000000) := imul_px (-772353409/2000000000) (-237430797/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1404548657/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-673208851/5000000000) := imul_px (-1404548657/10000000000) (-673208851/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-594103161/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-960930103/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1365415311/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1577669667/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (101827482395646513551/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (101827482395646513551/4096000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6302641/1048576) (6315087/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6161/1024) (6223/1048576) (by norm_num) hx6
  have hc6r : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9662399193/10000000000) := cos_encl2 _ (6161/1024) (isub (2407740197/2500000000) (9662399193/10000000000) (imul_nn (1205824381/1250000000) (9646764933/10000000000) pt52.1 hd6.1 (by norm_num)) (imul_nx (-781713/500000000) (781713/500000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1288538397/5000000000) := sin_encl2 _ (6161/1024) (iadd (-672906199/2500000000) (-1288538397/5000000000) (imul_py (-329296749/1250000000) (-1317163799/5000000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-14312701/2500000000) (14312701/2500000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9662399193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1288538397/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3515275521/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1788234119/5000000000) := imul_nn (3515275521/10000000000) (1788234119/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-996285747/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-188125259/2000000000) := imul_px (-996285747/10000000000) (-188125259/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2327069199/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (523107627/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (92282391/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (159260843/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7r : (110588019680909412949/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (110588019680909412949/4096000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (61145/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3835/2048) (215/32768) (by norm_num) hx7
  have hc7r : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1454660523/5000000000) := cos_encl2 _ (3835/2048) (isub (-3034681077/10000000000) (-1454660523/5000000000) (imul_py (-2972033049/10000000000) (-1485984537/5000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-15662007/2500000000) (15662007/2500000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (597977659/625000000) := sin_encl2 _ (3835/2048) (iadd (9528436339/10000000000) (597977659/625000000) (imul_nn (4773968339/5000000000) (1909628441/2000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-19500339/10000000000) (19500339/10000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1454660523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (597977659/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-128901493/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-973697003/10000000000) := imul_px (-128901493/1250000000) (-973697003/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1594497439/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (65023421/200000000) := imul_nn (1594497439/5000000000) (65023421/200000000) hp7 hs7 (by norm_num)
  have hS7 : (259171451/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (410460283/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1779062221/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1944107211/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (118176742255153622731/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (118176742255153622731/4096000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3899653/1048576) (3914491/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7631/2048) (7419/1048576) (by norm_num) hx8
  have hc8r : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300734551/10000000000) := cos_encl2 _ (7631/2048) (isub (-2094755441/2500000000) (-8300734551/10000000000) (imul_py (-8339982533/10000000000) (-4169886891/5000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-39039231/10000000000) (39039231/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5458524759/10000000000) := sin_encl2 _ (7631/2048) (iadd (-1394169697/2500000000) (-5458524759/10000000000) (imul_py (-1379417707/2500000000) (-5517532719/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-1475199/250000000) (1475199/250000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300734551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5458524759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2643996069/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2577081929/10000000000) := imul_px (-2643996069/10000000000) (-2577081929/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-439929541/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1694677191/10000000000) := imul_px (-439929541/2500000000) (-1694677191/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-674069407/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-935240797/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (899203139/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2193537231/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (31217617488635381251/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (31217617488635381251/1024000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1403257/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5489/1024) (1927/262144) (by norm_num) hx9
  have hc9r : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (380890123/625000000) := cos_encl2 _ (5489/1024) (isub (597685887/1000000000) (380890123/625000000) (imul_nn (6035468883/10000000000) (1207126391/2000000000) pt55.1 hd9.1 (by norm_num)) (imul_nx (-58610013/10000000000) (58610013/10000000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7928568753/10000000000) := sin_encl2 _ (5489/1024) (iadd (-8017519089/10000000000) (-7928568753/10000000000) (imul_py (-7973151631/10000000000) (-7972936211/10000000000) pt55.2 hd9.1 (by norm_num)) (imul_px (-22183729/5000000000) (22183729/5000000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (380890123/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7928568753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (173664613/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (450353489/2500000000) := imul_nn (173664613/1000000000) (450353489/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-592480199/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-92149529/400000000) := imul_px (-592480199/2500000000) (-92149529/400000000) hp9 hs9 (by norm_num)
  have hS9 : (97126829/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (866173159/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-285757259/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-55100497/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (13085821341989143441/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (13085821341989143441/409600000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (34857/65536) (35863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1105/2048) (503/65536) (by norm_num) hx10
  have hc10r : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (269338337/312500000) := cos_encl2 _ (1105/2048) (isub (2134927901/2500000000) (269338337/312500000) (imul_nn (2144785711/2500000000) (1072424443/1250000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-985781/250000000) (985781/250000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601677369/5000000000) := sin_encl2 _ (1105/2048) (iadd (126787669/250000000) (2601677369/5000000000) (imul_nn (321084693/625000000) (513750641/1000000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-8231041/1250000000) (8231041/1250000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (269338337/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2601677369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1169264991/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (48060789/200000000) := imul_nn (1169264991/5000000000) (48060789/200000000) hp10 hc10 (by norm_num)
  have hi10 : (1388790531/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (725381019/5000000000) := imul_nn (1388790531/10000000000) (725381019/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1363518649/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3269212609/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (817276013/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (335140261/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (68137393124175485827/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (68137393124175485827/2048000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1944355/1048576) (1961181/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1907/1024) (8413/1048576) (by norm_num) hx11
  have hc11r : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2797032539/10000000000) := cos_encl2 _ (1907/1024) (isub (-2950820491/10000000000) (-2797032539/10000000000) (imul_py (-2873972767/10000000000) (-2873880263/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-19211931/2500000000) (19211931/2500000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9601173303/10000000000) := sin_encl2 _ (1907/1024) (iadd (9554747743/10000000000) (9601173303/10000000000) (imul_nn (478890319/500000000) (4789057333/5000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-23058637/10000000000) (23058637/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2797032539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9601173303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-780360877/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-725962057/10000000000) := imul_px (-780360877/10000000000) (-725962057/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (309988543/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2539083633/10000000000) := imul_nn (309988543/1250000000) (2539083633/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1946676421/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (317906319/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3297184357/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3879644677/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12r : (141219729814048577353/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (141219729814048577353/4096000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802565/262144) (806907/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6287/2048) (2171/262144) (by norm_num) hx12
  have hc12r : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9967976907/10000000000) := cos_encl2 _ (6287/2048) (isub (-9980196063/10000000000) (-9967976907/10000000000) (imul_py (-9974257511/10000000000) (-9973915459/10000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-742319/1250000000) (742319/1250000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (99959037/1250000000) := sin_encl2 _ (6287/2048) (iadd (158609983/2500000000) (99959037/1250000000) (imul_nn (358521909/5000000000) (71706841/1000000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-41301943/5000000000) (41301943/5000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9967976907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (99959037/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2514959183/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2463583749/10000000000) := imul_px (-2514959183/10000000000) (-2463583749/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (78400859/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (40302679/2000000000) := imul_nn (78400859/5000000000) (40302679/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-284141381/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (79666803/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (138159443/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (510144759/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp89 rp90 h1 h2
  have hx13r : (145768636933843301769/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (145768636933843301769/4096000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1093695/262144) (1098177/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4281/1024) (2241/262144) (by norm_num) hx13
  have hc13r : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15613559/31250000) := cos_encl2 _ (4281/1024) (isub (-5143893047/10000000000) (-15613559/31250000) (imul_py (-2535104299/5000000000) (-5070023329/10000000000) pt59.1 hd13.1 (by norm_num)) (imul_nx (-73684449/10000000000) (73684449/10000000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715135801/2000000000) := sin_encl2 _ (4281/1024) (iadd (-8662681717/10000000000) (-1715135801/2000000000) (imul_py (-8619337839/10000000000) (-8619022883/10000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-21671939/5000000000) (21671939/5000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-15613559/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1715135801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-123994311/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1180479679/10000000000) := imul_px (-123994311/1000000000) (-1180479679/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-104407619/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2026166567/10000000000) := imul_px (-104407619/500000000) (-2026166567/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-113014117/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-275203219/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (273166739/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (410998301/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (1874753338741392749/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (1874753338741392749/51200000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2726411/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2667/512) (4597/524288) (by norm_num) hx14
  have hc14r : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2420719631/5000000000) := cos_encl2 _ (2667/512) (isub (4687076467/10000000000) (2420719631/5000000000) (imul_nn (2382083147/5000000000) (952869887/2000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-77089827/10000000000) (77089827/10000000000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749985103/10000000000) := sin_encl2 _ (2667/512) (iadd (-8833871479/10000000000) (-8749985103/10000000000) (imul_py (-4396048637/5000000000) (-2197939827/2500000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-8354841/2000000000) (8354841/2000000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2420719631/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749985103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1062196251/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1120035831/10000000000) := imul_nn (1062196251/10000000000) (1120035831/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1021829671/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-15863537/80000000) := imul_px (-1021829671/5000000000) (-15863537/80000000) hp14 hs14 (by norm_num)
  have hS14 : (-746029621/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3844591/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-677825647/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (3602469/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp93 rp94 h1 h2
  have hx15r : (153901200978786332201/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (153901200978786332201/4096000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3228325/524288) (3237723/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12629/2048) (4699/524288) (by norm_num) hx15
  have hc15r : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9942438461/10000000000) := cos_encl2 _ (12629/2048) (isub (396846861/400000000) (9942438461/10000000000) (imul_nn (310362673/312500000) (198640089/200000000) pt61.1 hd15.1 (by norm_num)) (imul_nx (-10434011/10000000000) (10434011/10000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-21502091/200000000) := sin_encl2 _ (12629/2048) (iadd (-626592549/5000000000) (-21502091/200000000) (imul_py (-291042051/2500000000) (-291030361/2500000000) pt61.2 hd15.1 (by norm_num)) (imul_px (-44508447/5000000000) (44508447/5000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9942438461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-21502091/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (270346891/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (553439479/2500000000) := imul_nn (270346891/1250000000) (553439479/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-279030989/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-58592107/2500000000) := imul_px (-279030989/10000000000) (-58592107/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1416745507/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2232980871/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-239214159/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-20289881/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (78784494836777814851/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (78784494836777814851/2048000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (403415/524288) (413225/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1595/2048) (4905/524288) (by norm_num) hx16
  have hc16r : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (448951599/625000000) := cos_encl2 _ (1595/2048) (isub (3525740713/5000000000) (448951599/625000000) (imul_nn (3558598881/5000000000) (55605541/78125000) pt62.1 hd16.1 (by norm_num)) (imul_px (-4107271/625000000) (4107271/625000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3545453757/5000000000) := sin_encl2 _ (1595/2048) (iadd (1739355937/2500000000) (3545453757/5000000000) (imul_nn (7024011927/10000000000) (1404863867/2000000000) pt62.2 hd16.1 (by norm_num)) (imul_px (-66588179/10000000000) (66588179/10000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (448951599/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3545453757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1482390439/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (192894333/1250000000) := imul_nn (1482390439/10000000000) (192894333/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (73130863/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1523322201/10000000000) := imul_nn (73130863/500000000) (1523322201/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1449567973/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (755227107/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31610039/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1361003153/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp97 rp98 h1 h2
  have hx17r : (40253586889001347589/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (40253586889001347589/1024000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (422321/262144) (427343/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3319/2048) (2511/262144) (by norm_num) hx17
  have hc17r : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80438879/2000000000) := cos_encl2 _ (3319/2048) (isub (-593553741/10000000000) (-80438879/2000000000) (imul_py (-497885489/10000000000) (-497862647/10000000000) pt63.1 hd17.1 (by norm_num)) (imul_px (-23917063/2500000000) (23917063/2500000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992366911/10000000000) := sin_encl2 _ (3319/2048) (iadd (9982370523/10000000000) (9992366911/10000000000) (imul_nn (4993569811/5000000000) (2496899453/2500000000) pt63.2 hd17.1 (by norm_num)) (imul_nx (-4769099/10000000000) (4769099/10000000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-80438879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992366911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-6164753/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-81716209/10000000000) := imul_px (-6164753/500000000) (-81716209/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1014088569/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (518912353/2500000000) := imul_nn (1014088569/5000000000) (518912353/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1387920443/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1847209663/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1266968881/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (687330513/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1645171107/10000000000) (-1214430387/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (3515776781/1000000000) (47705369029/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-104800801/500000000) (-1389175553/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (31416580683/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (45101763089/10000000000) := iadd (31416580683/10000000000) (45101763089/10000000000) (iadd (33512596703/10000000000) (23245469321/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38514114597/10000000000) (51283519053/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-765192173/5000000000) (-110859777/1000000000) hM hI17 (by norm_num)
  have f3 := icmul (17239505673/5000000000) (8821510001/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4336672363/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (18334892053/10000000000) := isub (4336672363/10000000000) (18334892053/10000000000) (isub (39622712367/10000000000) (52813903399/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (35750841/10000000000) (53618/9765625) hM hr17 (by norm_num)
  have u2 := imul_nn (28140462629/10000000000) (28812811101/10000000000) hT hi17 (by norm_num)
  have hY := iadd (2817621347/1000000000) (28867715933/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1711501593/10000000000) (-1133792449/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-924312629/10000000000) (-887327497/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-51510881/625000000) (-10473991/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-38588460207/200000000) (-240939407423/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (15175514221/10000000000) (17351684571/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (7875461989/5000000000) (23788832583/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (30778631/100000000) (900400347/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (9414393539/5000000000) (27390433971/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2139377/100000000) (-124008549/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-200240286847/5000000000) (-195467119111/5000000000) hw hi17 (by norm_num)
  have hZI := isub (195360150261/5000000000) (80071313029/2000000000) g3 g4 (by norm_num)
  have hPR2 : (17075020691/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (7786980797/2500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6356707863/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (5177377821/2500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17075020691/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6356707863/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (71/128) (9/16) (28429/2048) (1742511/8388608) (17075020691/10000000000) (6356707863/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt99.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt99.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt99.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt99.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6712844561/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6670149939/10000000000) := imul_px (-6712844561/10000000000) (-6670149939/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1370696721/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-83218381/625000000) := imul_px (-1370696721/10000000000) (-83218381/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3287155439/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3329850061/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1370696721/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-83218381/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt100.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt100.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt100.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt100.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4936775413/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2438561653/5000000000) := imul_px (-4936775413/10000000000) (-2438561653/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (473397667/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (605854457/2500000000) := imul_nn (473397667/2000000000) (605854457/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-824809987/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-309454649/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (498145807/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (272980933/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2131617073/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2163548887/5000000000) := imul_nn (2131617073/5000000000) (2163548887/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (177780899/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (229812111/1250000000) := imul_nn (177780899/1000000000) (229812111/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (653403543/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2779824529/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (693525151/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (146521031/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3895765433/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-383145857/1000000000) := imul_px (-3895765433/10000000000) (-383145857/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1464604957/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-702172173/5000000000) := imul_px (-1464604957/10000000000) (-702172173/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1282151261/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1051634041/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1309495647/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (763038137/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt103.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt103.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt103.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt103.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (894055101/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3638008787/10000000000) := imul_nn (894055101/2500000000) (3638008787/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-242010501/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-182353331/2000000000) := imul_px (-242010501/2500000000) (-182353331/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2294069143/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1293187373/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (341453643/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (614309619/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt104.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt104.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt104.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt104.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-43619569/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1031158111/10000000000) := imul_px (-43619569/400000000) (-1031158111/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (805973509/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (821882477/2500000000) := imul_nn (805973509/2500000000) (821882477/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (601789959/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (311043327/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3565347679/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3901839527/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt105.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt105.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt105.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt105.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1331525343/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2595051379/10000000000) := imul_px (-1331525343/5000000000) (-2595051379/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1824675483/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-879255447/5000000000) := imul_px (-1824675483/10000000000) (-879255447/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-91216923/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-129979343/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (435168049/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2143328633/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt106.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt106.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt106.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt106.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (225167939/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (93361267/500000000) := imul_nn (225167939/1250000000) (93361267/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2384284531/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-579267491/2500000000) := imul_px (-2384284531/10000000000) (-579267491/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (42734093/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (206847649/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-128722467/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-173741331/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt107.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt107.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt107.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt107.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2358808503/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2424525311/10000000000) := imul_nn (2358808503/10000000000) (2424525311/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (58012277/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (15135217/100000000) := imul_nn (58012277/400000000) (15135217/100000000) hp10 hs10 (by norm_num)
  have hS10 : (2700681247/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3251915907/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (80669459/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1339780369/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt108.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt108.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt108.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt108.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-33405027/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-389695213/5000000000) := imul_px (-33405027/400000000) (-389695213/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (502868337/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (514993451/2000000000) := imul_nn (502868337/2000000000) (514993451/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (466388893/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2472525481/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (132841451/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (489343453/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt109.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt109.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt109.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt109.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2566567117/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-628695637/2500000000) := imul_px (-2566567117/10000000000) (-628695637/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (29774003/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (16441151/1000000000) := imul_nn (29774003/2500000000) (16441151/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-140202309/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-42257067/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3440132287/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2039579567/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt110.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt110.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt110.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt110.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1230126901/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1169274427/10000000000) := imul_px (-1230126901/10000000000) (-1169274427/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-107533919/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1043661021/5000000000) := imul_px (-107533919/500000000) (-1043661021/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-965569223/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-605765747/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1289453907/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (497959273/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (279992581/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (235924463/2000000000) := imul_nn (279992581/2500000000) (235924463/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2066513067/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2004190477/10000000000) := imul_px (-2066513067/10000000000) (-2004190477/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-405584061/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-31909179/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-19426479/250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-2470677/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt112.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt112.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt112.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt112.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2213663561/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (453034921/2000000000) := imul_nn (2213663561/10000000000) (453034921/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-244532029/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-99506771/5000000000) := imul_px (-244532029/10000000000) (-99506771/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1402495439/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1116632713/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1021591189/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-211366927/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt113.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt113.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt113.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt113.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1486551011/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1548108171/10000000000) := imul_nn (1486551011/10000000000) (1548108171/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (761617431/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (198114071/1250000000) := imul_nn (761617431/5000000000) (198114071/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (57780929/200000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3781373597/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (501643673/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1373545641/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt114.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt114.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt114.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt114.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-82555717/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-30572721/2500000000) := imul_px (-82555717/5000000000) (-30572721/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2070945117/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1060068921/5000000000) := imul_nn (2070945117/10000000000) (1060068921/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (340491877/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3659082713/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (257258879/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3493683483/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1644187974479742581/40960000000000000) := imul_nn (10271297338150415387/256000000000000000) (1644187974479742581/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540731/1048576) (2560837/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2491/1024) (10053/1048576) (by norm_num) hx18
  have hc18r : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3763762771/5000000000) := cos_encl2 _ (2491/1024) (isub (-1530542339/2000000000) (-3763762771/5000000000) (imul_py (-7590293037/10000000000) (-37949721/50000000) pt115.1 hd18.1 (by norm_num)) (imul_px (-31209329/5000000000) (31209329/5000000000) pt115.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583334941/10000000000) := sin_encl2 _ (2491/1024) (iadd (6437495077/10000000000) (6583334941/10000000000) (imul_nn (3255132701/5000000000) (813820577/1250000000) pt115.2 hd18.1 (by norm_num)) (imul_nx (-2910813/400000000) (2910813/400000000) pt115.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3763762771/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583334941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-196901299/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-757422099/5000000000) := imul_px (-196901299/1250000000) (-757422099/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (5181943/40000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (271018641/2000000000) := imul_nn (5181943/40000000) (271018641/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (71795289/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (428847703/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (193403727/500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (303048543/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp117 rp118 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4187360283248347709/102400000000000000) := imul_nn (83707455738695971071/2048000000000000000) (4187360283248347709/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3327829/1048576) (3348651/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (815/256) (10411/1048576) (by norm_num) hx19
  have hc19r : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997303887/2000000000) := cos_encl2 _ (815/256) (isub (-624709361/625000000) (-1997303887/2000000000) (imul_py (-9991180837/10000000000) (-4995344187/5000000000) pt116.1 hd19.1 (by norm_num)) (imul_nx (-4168939/10000000000) (4168939/10000000000) pt116.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-320667317/10000000000) := sin_encl2 _ (815/256) (iadd (-519086957/10000000000) (-320667317/10000000000) (imul_py (-209943743/5000000000) (-104966697/2500000000) pt116.2 hd19.1 (by norm_num)) (imul_nx (-99199471/10000000000) (99199471/10000000000) pt116.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1997303887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-320667317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1997468409/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-78012683/400000000) := imul_px (-1997468409/10000000000) (-78012683/400000000) hp19 hc19 (by norm_num)
  have hi19 : (-103734219/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-15656179/2500000000) := imul_px (-103734219/10000000000) (-15656179/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-169748757/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1212009/62500000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3764340321/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1196537993/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-87870653/10000000000) (96146757/2500000000) hM hS19 (by norm_num)
  have e2 := imul_nn (13063529173/2500000000) (66469788801/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-37951899771/10000000000) (-1482240977/400000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (3553586567/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (7449587851/2500000000) := iadd (3553586567/2500000000) (7449587851/2500000000) (iadd (52166246039/10000000000) (66854375829/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5893651149/5000000000) (1346584609/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2168725113/10000000000) (-1676307799/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-1970950161/10000000000) (-297467401/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-1784224979/2000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1708211123/2500000000) := isub (-1784224979/2000000000) (1708211123/2500000000) (isub (-10110994499/10000000000) (4861894331/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (217125143/2500000000) (905102873/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1440654553/10000000000) (-434657727/5000000000) hT hi19 (by norm_num)
  have hY := iadd (-572153981/10000000000) (35787419/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6935180081/2500000000) (-27073029357/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (1742973/625000000) (5875571/1250000000) hM hi19 (by norm_num)
  have hYI := isub (-6946931223/2500000000) (-1084036677/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-60351939071/312500000) (-192935343027/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13013763427/10000000000) (15189933777/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (94071273469/2500000000) (96440873373/2500000000) hw hr19 (by norm_num)
  have g2 := imul_px (-19696449/1250000000) (-81498323/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (94031880571/2500000000) (385681995169/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1517070643/5000000000) (-1269048251/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (12082521063/10000000000) (20033796047/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-23067937333/10000000000) (-2924123513/2000000000) g3 g4 (by norm_num)
  have hPR2 : (15846134673/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (15888008047/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4528158403/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (20662581423/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15846134673/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4528158403/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (35/64) (71/128) (56885/4096) (3352755/16777216) (15846134673/10000000000) (4528158403/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (56885/4096) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56885/4096) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3942967736609951139/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (3942967736609951139/409600000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3505599/1048576) (3510849/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1713/512) (2625/1048576) (by norm_num) hx2
  have hc2r : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9787311787/10000000000) := cos_encl2 _ (1713/512) (isub (-9797491047/10000000000) (-9787311787/10000000000) (imul_py (-244810419/250000000) (-4896193037/5000000000) pt119.1 hd2.1 (by norm_num)) (imul_nx (-5074287/10000000000) (5074287/10000000000) pt119.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2002441127/10000000000) := sin_encl2 _ (1713/512) (iadd (-256434507/1250000000) (-2002441127/10000000000) (imul_py (-253370221/1250000000) (-405391083/2000000000) pt119.2 hd2.1 (by norm_num)) (imul_nx (-1532143/625000000) (1532143/625000000) pt119.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9787311787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2002441127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-838299481/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6663244653/10000000000) := imul_px (-838299481/1250000000) (-6663244653/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-140423813/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1363270673/10000000000) := imul_px (-140423813/1000000000) (-1363270673/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (411700519/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3336755347/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-140423813/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1363270673/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (6249456004083242053/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (6249456004083242053/409600000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2821811/1048576) (2829645/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5519/2048) (3917/1048576) (by norm_num) hx3
  have hc3r : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9002277713/10000000000) := cos_encl2 _ (5519/2048) (isub (-2258654929/2500000000) (-9002277713/10000000000) (imul_py (-9018480177/10000000000) (-2254604313/2500000000) pt120.1 hd3.1 (by norm_num)) (imul_px (-16139539/10000000000) (16139539/10000000000) pt120.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4354223061/10000000000) := sin_encl2 _ (5519/2048) (iadd (857363017/2000000000) (4354223061/10000000000) (imul_nn (540063/1250000) (2160267073/5000000000) pt120.2 hd3.1 (by norm_num)) (imul_nx (-6737783/2000000000) (6737783/2000000000) pt120.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9002277713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4354223061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-619290383/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4894396017/10000000000) := imul_px (-619290383/1250000000) (-4894396017/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2330673563/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2387729469/10000000000) := imul_nn (2330673563/10000000000) (2387729469/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-25948733/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-155764067/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (926435433/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (256114699/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (7885935473225192583/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (7885935473225192583/409600000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (211325/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (835/2048) (2435/524288) (by norm_num) hx4
  have hc4r : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367948349/400000000) := cos_encl2 _ (835/2048) (isub (1145222313/1250000000) (367948349/400000000) (imul_nn (2295048527/2500000000) (9180293121/10000000000) pt121.1 hd4.1 (by norm_num)) (imul_px (-4603901/2500000000) (4603901/2500000000) pt121.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (801552429/2000000000) := sin_encl2 _ (835/2048) (iadd (3922445583/10000000000) (801552429/2000000000) (imul_nn (3965082481/10000000000) (3965125247/10000000000) pt121.2 hd4.1 (by norm_num)) (imul_px (-21318449/5000000000) (21318449/5000000000) pt121.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (367948349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (801552429/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2123217699/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2154990873/5000000000) := imul_nn (2123217699/5000000000) (2154990873/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (72721303/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1877805049/10000000000) := imul_nn (72721303/400000000) (1877805049/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1292858243/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (688085269/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (343058501/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (580452769/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (18310575129752140959/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (18310575129752140959/819200000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3671919/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7183/2048) (5777/1048576) (by norm_num) hx5
  have hc5r : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318778741/10000000000) := cos_encl2 _ (7183/2048) (isub (-9358327121/10000000000) (-9318778741/10000000000) (imul_py (-2334655949/2500000000) (-4669241033/5000000000) pt122.1 hd5.1 (by norm_num)) (imul_nx (-788133/400000000) (788133/400000000) pt122.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11015067/31250000) := sin_encl2 _ (7183/2048) (iadd (-906943927/2500000000) (-11015067/31250000) (imul_py (-3576325713/10000000000) (-715254287/2000000000) pt122.2 hd5.1 (by norm_num)) (imul_nx (-10289999/2000000000) (10289999/2000000000) pt122.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318778741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-11015067/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-970262289/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3816356523/10000000000) := imul_px (-970262289/2500000000) (-3816356523/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1504497083/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-22555221/156250000) := imul_px (-1504497083/10000000000) (-22555221/156250000) hp5 hs5 (by norm_num)
  have hS5 : (-129533267/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1064015447/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (49598837/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1458729701/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (20384847481396955617/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (20384847481396955617/819200000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3163539/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6185/1024) (3181/524288) (by norm_num) hx6
  have hc6r : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860230201/5000000000) := cos_encl2 _ (6185/1024) (isub (9691066909/10000000000) (4860230201/5000000000) (imul_nn (2426418583/2500000000) (9705852979/10000000000) pt123.1 hd6.1 (by norm_num)) (imul_nx (-14607423/10000000000) (14607423/10000000000) pt123.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469728543/2000000000) := sin_encl2 _ (6185/1024) (iadd (-308307901/1250000000) (-469728543/2000000000) (imul_py (-2407575119/10000000000) (-601882701/2500000000) pt123.2 hd6.1 (by norm_num)) (imul_px (-58888089/10000000000) (58888089/10000000000) pt123.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860230201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469728543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3587076499/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (456084741/1250000000) := imul_nn (3587076499/10000000000) (456084741/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-92581313/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-869332671/10000000000) := imul_px (-92581313/1000000000) (-869332671/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2291743829/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2584662481/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (62831559/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (58939703/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (22138619765791669883/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (22138619765791669883/819200000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1983841/1048576) (1997471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (243/128) (6815/1048576) (by norm_num) hx7
  have hc7r : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578251137/5000000000) := cos_encl2 _ (243/128) (isub (-3279641337/10000000000) (-1578251137/5000000000) (imul_py (-321810579/1000000000) (-3218037821/10000000000) pt124.1 hd7.1 (by norm_num)) (imul_px (-61535547/10000000000) (61535547/10000000000) pt124.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (296529879/312500000) := sin_encl2 _ (243/128) (iadd (2361731337/2500000000) (296529879/312500000) (imul_nn (9467840753/10000000000) (9468040723/10000000000) pt124.2 hd7.1 (by norm_num)) (imul_nx (-4183081/2000000000) (4183081/2000000000) pt124.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1578251137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (296529879/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1131523467/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-536303471/5000000000) := imul_px (-1131523467/10000000000) (-536303471/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (802536861/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1636913221/5000000000) := imul_nn (802536861/2500000000) (1636913221/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (580110181/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1512055539/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3524305239/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (241451467/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (23657806419680856677/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (23657806419680856677/819200000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (245525/65536) (246443/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (7687/2048) (459/65536) (by norm_num) hx8
  have hc8r : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8145581999/10000000000) := cos_encl2 _ (7687/2048) (isub (-8226237013/10000000000) (-8145581999/10000000000) (imul_py (-4093004947/5000000000) (-4092904559/5000000000) pt125.1 hd8.1 (by norm_num)) (imul_nx (-40227119/10000000000) (40227119/10000000000) pt125.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5686152289/10000000000) := sin_encl2 _ (7687/2048) (iadd (-725119907/1250000000) (-5686152289/10000000000) (imul_py (-5743626209/10000000000) (-717935667/1250000000) pt125.2 hd8.1 (by norm_num)) (imul_nx (-57333047/10000000000) (57333047/10000000000) pt125.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8145581999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5686152289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1319149631/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2570331841/10000000000) := imul_px (-1319149631/5000000000) (-2570331841/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1860469921/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-224282597/1250000000) := imul_px (-1860469921/10000000000) (-224282597/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-14780789/100000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-529138151/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (831917659/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (258620337/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (6249456004085881517/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (6249456004085881517/204800000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2821811/524288) (2829645/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5519/1024) (3917/524288) (by norm_num) hx9
  have hc9r : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6324818583/10000000000) := cos_encl2 _ (5519/1024) (isub (3104100203/5000000000) (6324818583/10000000000) (imul_nn (195825689/312500000) (6266596941/10000000000) pt126.1 hd9.1 (by norm_num)) (imul_nx (-29110821/5000000000) (29110821/5000000000) pt126.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3872947271/5000000000) := sin_encl2 _ (5519/1024) (iadd (-1567949717/2000000000) (-3872947271/5000000000) (imul_py (-7792930309/10000000000) (-3896356409/5000000000) pt126.2 hd9.1 (by norm_num)) (imul_px (-11704569/2500000000) (11704569/2500000000) pt126.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6324818583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3872947271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (458774349/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (380388097/2000000000) := imul_nn (458774349/2500000000) (380388097/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1178748057/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-228962823/1000000000) := imul_px (-1178748057/5000000000) (-228962823/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (2789207/78125000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (843664183/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-173415199/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-110332767/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (2619651060298261247/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (2619651060298261247/81920000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (294769/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1167/2048) (3983/524288) (by norm_num) hx10
  have hc10r : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4230471317/5000000000) := cos_encl2 _ (1167/2048) (isub (4189365389/5000000000) (4230471317/5000000000) (imul_nn (4209857609/5000000000) (4209979097/5000000000) pt127.1 hd10.1 (by norm_num)) (imul_px (-1024611/250000000) (1024611/250000000) pt127.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5458806667/10000000000) := sin_encl2 _ (1167/2048) (iadd (5330718653/10000000000) (5458806667/10000000000) (imul_nn (269734241/500000000) (10789681/20000000) pt127.2 hd10.1 (by norm_num)) (imul_px (-63966167/10000000000) (63966167/10000000000) pt127.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4230471317/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5458806667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1168047553/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2401839403/10000000000) := imul_nn (1168047553/5000000000) (2401839403/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1486271141/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (193701481/1250000000) := imul_nn (1486271141/10000000000) (193701481/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1346556801/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1622751793/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (158522069/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (664473157/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (13640427259308203309/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (13640427259308203309/409600000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1977503/1048576) (1994593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3879/2048) (8545/1048576) (by norm_num) hx11
  have hc11r : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549545409/5000000000) := cos_encl2 _ (3879/2048) (isub (-1626869103/5000000000) (-1549545409/5000000000) (imul_py (-3176467249/10000000000) (-127054471/400000000) pt128.1 hd11.1 (by norm_num)) (imul_px (-77270957/10000000000) (77270957/10000000000) pt128.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (475398841/500000000) := sin_encl2 _ (3879/2048) (iadd (4727945487/5000000000) (475398841/500000000) (imul_nn (9481776473/10000000000) (9482091321/10000000000) pt128.2 hd11.1 (by norm_num)) (imul_nx (-25885499/10000000000) (25885499/10000000000) pt128.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1549545409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (475398841/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-438370367/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-51223179/625000000) := imul_px (-438370367/5000000000) (-51223179/625000000) hp11 hc11 (by norm_num)
  have hi11 : (500132019/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (512397129/2000000000) := imul_nn (500132019/2000000000) (512397129/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (454093217/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1212966361/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (82331761/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3890931959/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (28270782954627415751/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (28270782954627415751/819200000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3244611/1048576) (3261885/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3177/1024) (8637/1048576) (by norm_num) hx12
  have hc12r : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988820099/10000000000) := cos_encl2 _ (3177/1024) (isub (-9995591037/10000000000) (-9988820099/10000000000) (imul_py (-1998475011/2000000000) (-9992036081/10000000000) pt129.1 hd12.1 (by norm_num)) (imul_px (-1607991/5000000000) (1607991/5000000000) pt129.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472742691/10000000000) := sin_encl2 _ (3177/1024) (iadd (61623471/2000000000) (472742691/10000000000) (imul_nn (1952117/50000000) (195218323/5000000000) pt129.2 hd12.1 (by norm_num)) (imul_nx (-16461209/2000000000) (16461209/2000000000) pt129.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9988820099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (472742691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-12841077/50000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1258564709/5000000000) := imul_px (-12841077/50000000) (-1258564709/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (77643931/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (121464059/10000000000) := imul_nn (77643931/10000000000) (121464059/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-187960633/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-11399587/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3370914371/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2006198009/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (29181428839829234823/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (29181428839829234823/819200000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4410165/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8631/2048) (8907/1048576) (by norm_num) hx13
  have hc13r : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-940438223/2000000000) := cos_encl2 _ (8631/2048) (isub (-4851613681/10000000000) (-940438223/2000000000) (imul_py (-4776988569/10000000000) (-4776816227/10000000000) pt130.1 hd13.1 (by norm_num)) (imul_nx (-9328139/1250000000) (9328139/1250000000) pt130.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8744342001/10000000000) := sin_encl2 _ (8631/2048) (iadd (-1765162807/2000000000) (-8744342001/10000000000) (imul_py (-2196309123/2500000000) (-1098114943/1250000000) pt130.2 hd13.1 (by norm_num)) (imul_nx (-40577543/10000000000) (40577543/10000000000) pt130.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-940438223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8744342001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-596580017/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1133468797/10000000000) := imul_px (-596580017/5000000000) (-1133468797/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1085268661/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1053917053/5000000000) := imul_px (-1085268661/5000000000) (-1053917053/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-972501283/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1224665493/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1200377049/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (238070239/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (375306940487776483/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (375306940487776483/10240000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5489043/1048576) (5507693/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10739/2048) (9325/1048576) (by norm_num) hx14
  have hc14r : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142902451/10000000000) := cos_encl2 _ (10739/2048) (isub (2494678371/5000000000) (5142902451/10000000000) (imul_nn (5066029429/10000000000) (1266557441/2500000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-76672687/10000000000) (76672687/10000000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2144070531/2500000000) := sin_encl2 _ (10739/2048) (iadd (-8666731147/10000000000) (-2144070531/2500000000) (imul_py (-8621677099/10000000000) (-2155334043/2500000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-1407939/312500000) (1407939/312500000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5142902451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2144070531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (11542541/100000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1214562149/10000000000) := imul_nn (11542541/100000000) (1214562149/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2046759337/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-396813029/2000000000) := imul_px (-2046759337/10000000000) (-396813029/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-395374233/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-631459/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-52898893/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-79503233/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (30809487137929160167/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (30809487137929160167/819200000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3246983/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6351/1024) (4729/524288) (by norm_num) hx15
  have hc15r : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987242251/5000000000) := cos_encl2 _ (6351/1024) (isub (9959476231/10000000000) (4987242251/5000000000) (imul_nn (9966777639/10000000000) (4983591547/5000000000) pt132.1 hd15.1 (by norm_num)) (imul_nx (-228169/312500000) (228169/312500000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719546599/10000000000) := sin_encl2 _ (6351/1024) (iadd (-899384557/10000000000) (-719546599/10000000000) (imul_py (-809482043/10000000000) (-809449113/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-44951257/5000000000) (44951257/5000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4987242251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-719546599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1108774267/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (283547543/1250000000) := imul_nn (1108774267/5000000000) (283547543/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-204536511/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-16021219/1000000000) := imul_px (-204536511/10000000000) (-16021219/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (356700017/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2258277/10000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1050918799/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-239715423/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (15771870946455652717/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (15771870946455652717/409600000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (845301/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (835/1024) (9739/1048576) (by norm_num) hx16
  have hc16r : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6923173669/10000000000) := cos_encl2 _ (835/1024) (isub (1696910837/2500000000) (6923173669/10000000000) (imul_nn (6855260661/10000000000) (1713889089/2500000000) pt133.1 hd16.1 (by norm_num)) (imul_px (-67617313/10000000000) (67617313/10000000000) pt133.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835968919/2500000000) := sin_encl2 _ (835/1024) (iadd (7216215123/10000000000) (1835968919/2500000000) (imul_nn (3639944197/5000000000) (1456040481/2000000000) pt133.2 hd16.1 (by norm_num)) (imul_px (-63673271/10000000000) (63673271/10000000000) pt133.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6923173669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1835968919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1458170683/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (47495493/312500000) := imul_nn (1458170683/10000000000) (47495493/312500000) hp16 hc16 (by norm_num)
  have hi16 : (775119787/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (25190831/156250000) := imul_nn (775119787/5000000000) (25190831/156250000) hp16 hs16 (by norm_num)
  have hS16 : (2884970751/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (472266597/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (19972831/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1372497761/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (8058367053829218763/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (8058367053829218763/204800000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1728433/1048576) (1748047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3395/2048) (9807/1048576) (by norm_num) hx17
  have hc17r : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774879417/10000000000) := cos_encl2 _ (3395/2048) (isub (-240316233/2500000000) (-774879417/10000000000) (imul_py (-868091159/10000000000) (-86805319/1000000000) pt134.1 hd17.1 (by norm_num)) (imul_px (-93173773/10000000000) (93173773/10000000000) pt134.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246296077/1250000000) := sin_encl2 _ (3395/2048) (iadd (1244211867/1250000000) (1246296077/1250000000) (imul_nn (9961813919/10000000000) (9962249633/10000000000) pt134.2 hd17.1 (by norm_num)) (imul_nx (-8118983/10000000000) (8118983/10000000000) pt134.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-774879417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1246296077/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-25518299/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-10060027/625000000) := imul_px (-25518299/1250000000) (-10060027/625000000) hp17 hc17 (by norm_num)
  have hi17 : (2067613367/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2117433711/10000000000) := imul_nn (2067613367/10000000000) (2117433711/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2680824359/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (452146543/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1283467071/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (218120717/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (4110469936196745431/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (4110469936196745431/102400000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2560689/1048576) (2580815/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5021/2048) (10063/1048576) (by norm_num) hx18
  have hc18r : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-306058091/400000000) := cos_encl2 _ (5021/2048) (isub (-7773972173/10000000000) (-306058091/400000000) (imul_py (-1928222453/2500000000) (-1928133659/2500000000) pt135.1 hd18.1 (by norm_num)) (imul_px (-61082361/10000000000) (61082361/10000000000) pt135.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438870449/10000000000) := sin_encl2 _ (5021/2048) (iadd (1258107769/2000000000) (6438870449/10000000000) (imul_nn (6364558097/10000000000) (6364851197/10000000000) pt135.2 hd18.1 (by norm_num)) (imul_nx (-18504813/2500000000) (18504813/2500000000) pt135.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-306058091/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6438870449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-50005321/312500000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-12029557/78125000) := imul_px (-50005321/312500000) (-12029557/78125000) hp18 hc18 (by norm_num)
  have hi18 : (1265912181/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1325357083/10000000000) := imul_nn (1265912181/10000000000) (1325357083/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1080654087/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (259673631/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3832846323/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (963057711/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp117 rp118 h1 h2
  have hx19r : (33498882265965882123/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (33498882265965882123/819200000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1673935/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6559/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4987437071/5000000000) := cos_encl2 _ (6559/2048) (isub (-4993694273/5000000000) (-4987437071/5000000000) (imul_py (-1247671737/1250000000) (-1247611099/1250000000) pt136.1 hd19.1 (by norm_num)) (imul_nx (-120293/200000000) (120293/200000000) pt136.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102324947/2000000000) := sin_encl2 _ (6559/2048) (iadd (-44279301/625000000) (-102324947/2000000000) (imul_py (-610061601/10000000000) (-12200639/200000000) pt136.2 hd19.1 (by norm_num)) (imul_nx (-19681443/2000000000) (19681443/2000000000) pt136.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4987437071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-102324947/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-997938719/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-243505351/1250000000) := imul_px (-997938719/5000000000) (-243505351/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-70790123/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-4995887/500000000) := imul_px (-70790123/5000000000) (-4995887/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-915223351/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (404207/31250000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3691266077/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (943074163/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-11722003/2000000000) (414710581/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (25632039891/5000000000) (13103573429/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-18960835661/5000000000) (-4626601669/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (2656759689/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (14459882187/5000000000) := iadd (2656759689/2000000000) (14459882187/5000000000) (iadd (51205469767/10000000000) (32966288863/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3179149863/2500000000) (898602687/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2136652401/10000000000) (-410941731/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-1345012337/5000000000) (-94921853/500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-2293598867/2500000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (6623882449/10000000000) := isub (-2293598867/2500000000) (6623882449/10000000000) (isub (-692052033/625000000) (157354311/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (216871953/2500000000) (180876393/2000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1967191153/10000000000) (-1387651523/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-1099703341/10000000000) (-241634779/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13865890717/5000000000) (-27054300569/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (22247309/5000000000) (64153549/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-27795934983/10000000000) (-27098795187/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-483273353577/2500000000) (-193118392527/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13019943237/10000000000) (3039428711/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (188101447827/5000000000) (385821753117/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-215161533/10000000000) (-13009233/1000000000) hwi hi19 (by norm_num)
  have hZ := iadd (375987734121/10000000000) (385691660787/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-606632719/2000000000) (-1268170339/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (19295953333/10000000000) (13684392057/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-30401947709/10000000000) (-21832294011/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15174502233/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (31161246137/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4241660249/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (10213047133/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15174502233/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4241660249/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (35/64) (71/128) (3557/256) (3352755/16777216) (15174502233/10000000000) (4241660249/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt99.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt99.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt99.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt99.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-834573943/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6634126931/10000000000) := imul_px (-834573943/1250000000) (-6634126931/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-340823553/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-132430319/1000000000) := imul_px (-340823553/2500000000) (-132430319/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (415426057/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3365873069/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-340823553/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-132430319/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt100.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt100.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt100.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt100.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4894584861/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2417721277/5000000000) := imul_px (-4894584861/10000000000) (-2417721277/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2346759637/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2402706873/10000000000) := imul_nn (2346759637/10000000000) (2402706873/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-314235281/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-293913897/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (39338617/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1078403683/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4217310417/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1070121689/2500000000) := imul_nn (4217310417/10000000000) (1070121689/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (43966459/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (454673201/2500000000) := imul_nn (43966459/250000000) (454673201/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (661533503/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2810917271/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (548424757/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2897096487/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-961772029/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3783584019/10000000000) := imul_px (-961772029/2500000000) (-3783584019/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-72315241/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1386796889/10000000000) := imul_px (-72315241/500000000) (-1386796889/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-150119263/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-243166687/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (259163793/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (755149799/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt103.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt103.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt103.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt103.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (881627227/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1793719173/5000000000) := imul_nn (881627227/2500000000) (1793719173/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-954585657/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-44954629/500000000) := imul_px (-954585657/10000000000) (-44954629/500000000) hp6 hs6 (by norm_num)
  have hS6 : (581388701/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1307385799/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (85308327/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (305603509/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt104.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt104.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt104.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt104.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-537018253/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1015600603/10000000000) := imul_px (-537018253/5000000000) (-1015600603/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3175253819/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3237929413/10000000000) := imul_nn (3175253819/10000000000) (3237929413/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (625759149/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (319834199/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3516487127/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3849136431/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt105.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt105.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt105.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt105.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-262013749/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-638308449/2500000000) := imul_px (-262013749/1000000000) (-638308449/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-448818029/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-865086811/5000000000) := imul_px (-448818029/2500000000) (-865086811/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-171077399/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-954062801/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1721215011/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2118962809/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt106.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt106.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt106.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt106.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1770685701/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (917723211/5000000000) := imul_nn (1770685701/10000000000) (917723211/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1171852807/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2277634791/10000000000) := imul_px (-1171852807/5000000000) (-2277634791/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (402066509/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (881383621/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-622490603/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-79335991/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt107.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt107.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt107.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt107.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (57918879/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1190650393/5000000000) := imul_nn (57918879/250000000) (1190650393/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1424450543/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1486538581/10000000000) := imul_nn (1424450543/10000000000) (1486538581/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2718821669/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3262684407/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (40097997/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1327866599/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt108.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt108.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt108.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt108.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-12806663/156250000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-764925719/10000000000) := imul_px (-12806663/156250000) (-764925719/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (38557469/156250000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (631794497/2500000000) := imul_nn (38557469/156250000) (631794497/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1899195237/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (78054959/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (817409489/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3855044587/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt109.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt109.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt109.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt109.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-503444409/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-246643339/1000000000) := imul_px (-503444409/2000000000) (-246643339/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (4672251/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (80625259/5000000000) := imul_nn (4672251/400000000) (80625259/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-77253351/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (15662649/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3386444231/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (803259021/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp89 rp90 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt110.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt110.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt110.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt110.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1205722207/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-45843079/400000000) := imul_px (-1205722207/10000000000) (-45843079/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-263501339/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2045911273/10000000000) := imul_px (-263501339/1250000000) (-2045911273/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-364749803/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1114751677/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1278433519/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (246297979/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (548557777/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (7222191/62500000) := imul_nn (548557777/5000000000) (7222191/62500000) hp14 hc14 (by norm_num)
  have hi14 : (-2024343131/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-122705737/625000000) := imul_px (-2024343131/10000000000) (-122705737/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-726633461/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (40798883/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-186477403/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (177301/250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp93 rp94 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt112.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt112.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt112.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt112.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (541830439/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2217754577/10000000000) := imul_nn (541830439/2500000000) (2217754577/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-239412903/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-38969461/2000000000) := imul_px (-239412903/10000000000) (-38969461/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (288137659/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (112927673/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-197064503/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-37551053/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt113.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt113.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt113.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt113.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (90918597/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (302987071/2000000000) := imul_nn (90918597/625000000) (302987071/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1490595349/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1550951109/10000000000) := imul_nn (1490595349/10000000000) (1550951109/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2895385847/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (754697763/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (252636417/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (340798961/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp97 rp98 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt114.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt114.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt114.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt114.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-161496893/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-119613797/10000000000) := imul_px (-161496893/10000000000) (-119613797/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (405121953/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2073724783/10000000000) := imul_nn (405121953/2000000000) (2073724783/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1366944477/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1826937509/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2530882599/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3436920627/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp137 rp138 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1644187974479742581/40960000000000000) := imul_nn (10271297338150415387/256000000000000000) (1644187974479742581/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540731/1048576) (2560837/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2491/1024) (10053/1048576) (by norm_num) hx18
  have hc18r : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3763762771/5000000000) := cos_encl2 _ (2491/1024) (isub (-1530542339/2000000000) (-3763762771/5000000000) (imul_py (-7590293037/10000000000) (-37949721/50000000) pt115.1 hd18.1 (by norm_num)) (imul_px (-31209329/5000000000) (31209329/5000000000) pt115.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583334941/10000000000) := sin_encl2 _ (2491/1024) (iadd (6437495077/10000000000) (6583334941/10000000000) (imul_nn (3255132701/5000000000) (813820577/1250000000) pt115.2 hd18.1 (by norm_num)) (imul_nx (-2910813/400000000) (2910813/400000000) pt115.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3763762771/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583334941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-96252439/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1481020797/10000000000) := imul_px (-96252439/625000000) (-1481020797/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (633280089/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1324836623/10000000000) := imul_nn (633280089/5000000000) (1324836623/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (119384993/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2172854221/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3797442777/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (19047029/40000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-483799573/5000000000) (-16322167/312500000) hM hS18 (by norm_num)
  have e2 := imul_nn (1647300731/312500000) (66130996379/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-866271951/312500000) (-13329187173/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (12012660907/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (38950312689/10000000000) := iadd (12012660907/5000000000) (38950312689/10000000000) (iadd (25873012123/5000000000) (13121737407/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16572245927/10000000000) (15088233931/5000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1060235013/5000000000) (-830690607/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (5699520801/2500000000) (11923529607/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-5613432073/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (2374713671/2500000000) := isub (-5613432073/10000000000) (2374713671/2500000000) (isub (18233627141/10000000000) (1009279309/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (323973299/5000000000) (171449657/2500000000) hM hr18 (by norm_num)
  have u2 := imul_nn (8790781079/5000000000) (9199625403/5000000000) hT hi18 (by norm_num)
  have hY := iadd (4557377189/2500000000) (9542524717/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21387968721/10000000000) (-20558564569/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-589966309/10000000000) (-554120077/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-5208462161/2500000000) (-998429913/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-38625070107/200000000) (-482336221337/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (15182723999/10000000000) (17359924317/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (142869994989/5000000000) (74355144087/2500000000) hw hr18 (by norm_num)
  have g2 := imul_nn (1922983361/10000000000) (2299906351/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (287662973339/10000000000) (299720482699/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2673496091/10000000000) (-2248592999/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-255859537219/10000000000) (-12218157007/500000000) hw hi18 (by norm_num)
  have hZI := isub (241689644049/10000000000) (12680547211/500000000) g3 g4 (by norm_num)
  have hPR2 : (15814570121/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (31223153139/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2744900297/5000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (5272475937/2500000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15814570121/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2744900297/5000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (71/128) (9/16) (56885/4096) (3376263/16777216) (15814570121/10000000000) (2744900297/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (56885/4096) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56885/4096) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (3942967736609951139/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (3942967736609951139/409600000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3505599/1048576) (3510849/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1713/512) (2625/1048576) (by norm_num) hx2
  have hc2r : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9787311787/10000000000) := cos_encl2 _ (1713/512) (isub (-9797491047/10000000000) (-9787311787/10000000000) (imul_py (-244810419/250000000) (-4896193037/5000000000) pt119.1 hd2.1 (by norm_num)) (imul_nx (-5074287/10000000000) (5074287/10000000000) pt119.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2002441127/10000000000) := sin_encl2 _ (1713/512) (iadd (-256434507/1250000000) (-2002441127/10000000000) (imul_py (-253370221/1250000000) (-405391083/2000000000) pt119.2 hd2.1 (by norm_num)) (imul_nx (-1532143/625000000) (1532143/625000000) pt119.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9787311787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2002441127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3335088829/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3313629469/5000000000) := imul_px (-3335088829/5000000000) (-3313629469/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-17458181/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1355908153/10000000000) := imul_px (-17458181/125000000) (-1355908153/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1664911171/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1686370531/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-17458181/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1355908153/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3r : (6249456004083242053/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (6249456004083242053/409600000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2821811/1048576) (2829645/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5519/2048) (3917/1048576) (by norm_num) hx3
  have hc3r : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9002277713/10000000000) := cos_encl2 _ (5519/2048) (isub (-2258654929/2500000000) (-9002277713/10000000000) (imul_py (-9018480177/10000000000) (-2254604313/2500000000) pt120.1 hd3.1 (by norm_num)) (imul_px (-16139539/10000000000) (16139539/10000000000) pt120.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4354223061/10000000000) := sin_encl2 _ (5519/2048) (iadd (857363017/2000000000) (4354223061/10000000000) (imul_nn (540063/1250000) (2160267073/5000000000) pt120.2 hd3.1 (by norm_num)) (imul_nx (-6737783/2000000000) (6737783/2000000000) pt120.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9002277713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4354223061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2455991273/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4852567649/10000000000) := imul_px (-2455991273/5000000000) (-4852567649/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1155377609/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (295915439/1250000000) := imul_nn (1155377609/5000000000) (295915439/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-395540051/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1479826587/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (457050369/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1011415359/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (7885935473225192583/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (7885935473225192583/409600000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (211325/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (835/2048) (2435/524288) (by norm_num) hx4
  have hc4r : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367948349/400000000) := cos_encl2 _ (835/2048) (isub (1145222313/1250000000) (367948349/400000000) (imul_nn (2295048527/2500000000) (9180293121/10000000000) pt121.1 hd4.1 (by norm_num)) (imul_px (-4603901/2500000000) (4603901/2500000000) pt121.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (801552429/2000000000) := sin_encl2 _ (835/2048) (iadd (3922445583/10000000000) (801552429/2000000000) (imul_nn (3965082481/10000000000) (3965125247/10000000000) pt121.2 hd4.1 (by norm_num)) (imul_px (-21318449/5000000000) (21318449/5000000000) pt121.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (367948349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (801552429/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2100346313/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4263555101/10000000000) := imul_nn (2100346313/5000000000) (4263555101/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (359689731/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (928788771/5000000000) := imul_nn (359689731/2000000000) (928788771/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1309266211/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1391864257/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2712549393/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2868992901/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (18310575129752140959/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (18310575129752140959/819200000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3671919/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7183/2048) (5777/1048576) (by norm_num) hx5
  have hc5r : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318778741/10000000000) := cos_encl2 _ (7183/2048) (isub (-9358327121/10000000000) (-9318778741/10000000000) (imul_py (-2334655949/2500000000) (-4669241033/5000000000) pt122.1 hd5.1 (by norm_num)) (imul_nx (-788133/400000000) (788133/400000000) pt122.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11015067/31250000) := sin_encl2 _ (7183/2048) (iadd (-906943927/2500000000) (-11015067/31250000) (imul_py (-3576325713/10000000000) (-715254287/2000000000) pt122.2 hd5.1 (by norm_num)) (imul_nx (-10289999/2000000000) (10289999/2000000000) pt122.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318778741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-11015067/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1916277859/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1884335337/5000000000) := imul_px (-1916277859/5000000000) (-1884335337/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1485698497/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-285099401/2000000000) := imul_px (-1485698497/10000000000) (-285099401/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-9484557/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-12311777/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (76678181/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (180436987/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (20384847481396955617/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (20384847481396955617/819200000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3163539/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6185/1024) (3181/524288) (by norm_num) hx6
  have hc6r : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860230201/5000000000) := cos_encl2 _ (6185/1024) (isub (9691066909/10000000000) (4860230201/5000000000) (imul_nn (2426418583/2500000000) (9705852979/10000000000) pt123.1 hd6.1 (by norm_num)) (imul_nx (-14607423/10000000000) (14607423/10000000000) pt123.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469728543/2000000000) := sin_encl2 _ (6185/1024) (iadd (-308307901/1250000000) (-469728543/2000000000) (imul_py (-2407575119/10000000000) (-601882701/2500000000) pt123.2 hd6.1 (by norm_num)) (imul_px (-58888089/10000000000) (58888089/10000000000) pt123.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860230201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469728543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1768607049/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (179897959/500000000) := imul_nn (1768607049/5000000000) (179897959/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-912943789/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-857248453/10000000000) := imul_px (-912943789/10000000000) (-857248453/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1161595401/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (130650851/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (313907107/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (586247443/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7r : (22138619765791669883/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (22138619765791669883/819200000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1983841/1048576) (1997471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (243/128) (6815/1048576) (by norm_num) hx7
  have hc7r : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578251137/5000000000) := cos_encl2 _ (243/128) (isub (-3279641337/10000000000) (-1578251137/5000000000) (imul_py (-321810579/1000000000) (-3218037821/10000000000) pt124.1 hd7.1 (by norm_num)) (imul_px (-61535547/10000000000) (61535547/10000000000) pt124.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (296529879/312500000) := sin_encl2 _ (243/128) (iadd (2361731337/2500000000) (296529879/312500000) (imul_nn (9467840753/10000000000) (9468040723/10000000000) pt124.2 hd7.1 (by norm_num)) (imul_nx (-4183081/2000000000) (4183081/2000000000) pt124.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1578251137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (296529879/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-222890329/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1056424079/10000000000) := imul_px (-222890329/2000000000) (-1056424079/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3161714627/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1612216349/5000000000) := imul_nn (3161714627/10000000000) (1612216349/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1208739157/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1556592941/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1737810867/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3810680141/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (23657806419680856677/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (23657806419680856677/819200000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (245525/65536) (246443/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (7687/2048) (459/65536) (by norm_num) hx8
  have hc8r : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8145581999/10000000000) := cos_encl2 _ (7687/2048) (isub (-8226237013/10000000000) (-8145581999/10000000000) (imul_py (-4093004947/5000000000) (-4092904559/5000000000) pt125.1 hd8.1 (by norm_num)) (imul_nx (-40227119/10000000000) (40227119/10000000000) pt125.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5686152289/10000000000) := sin_encl2 _ (7687/2048) (iadd (-725119907/1250000000) (-5686152289/10000000000) (imul_py (-5743626209/10000000000) (-717935667/1250000000) pt125.2 hd8.1 (by norm_num)) (imul_nx (-57333047/10000000000) (57333047/10000000000) pt125.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8145581999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5686152289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1297892459/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2528912597/10000000000) := imul_px (-1297892459/5000000000) (-2528912597/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-228811219/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-882673709/5000000000) := imul_px (-228811219/1250000000) (-882673709/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1387045761/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-121539957/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (822565991/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2045332723/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (6249456004085881517/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (6249456004085881517/204800000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2821811/524288) (2829645/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5519/1024) (3917/524288) (by norm_num) hx9
  have hc9r : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6324818583/10000000000) := cos_encl2 _ (5519/1024) (isub (3104100203/5000000000) (6324818583/10000000000) (imul_nn (195825689/312500000) (6266596941/10000000000) pt126.1 hd9.1 (by norm_num)) (imul_nx (-29110821/5000000000) (29110821/5000000000) pt126.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3872947271/5000000000) := sin_encl2 _ (5519/1024) (iadd (-1567949717/2000000000) (-3872947271/5000000000) (imul_py (-7792930309/10000000000) (-3896356409/5000000000) pt126.2 hd9.1 (by norm_num)) (imul_px (-11704569/2500000000) (11704569/2500000000) pt126.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6324818583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3872947271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (360773023/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1869570739/10000000000) := imul_nn (360773023/2000000000) (1869570739/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1158686559/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-22506601/100000000) := imul_px (-1158686559/5000000000) (-22506601/100000000) hp9 hs9 (by norm_num)
  have hS9 : (208409677/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (897251083/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-42015071/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-205327377/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (2619651060298261247/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (2619651060298261247/81920000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (294769/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1167/2048) (3983/524288) (by norm_num) hx10
  have hc10r : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4230471317/5000000000) := cos_encl2 _ (1167/2048) (isub (4189365389/5000000000) (4230471317/5000000000) (imul_nn (4209857609/5000000000) (4209979097/5000000000) pt127.1 hd10.1 (by norm_num)) (imul_px (-1024611/250000000) (1024611/250000000) pt127.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5458806667/10000000000) := sin_encl2 _ (1167/2048) (iadd (5330718653/10000000000) (5458806667/10000000000) (imul_nn (269734241/500000000) (10789681/20000000) pt127.2 hd10.1 (by norm_num)) (imul_px (-63966167/10000000000) (63966167/10000000000) pt127.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4230471317/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5458806667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2294446703/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (589754831/2500000000) := imul_nn (2294446703/10000000000) (589754831/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (729886791/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (47562041/312500000) := imul_nn (729886791/5000000000) (47562041/312500000) hp10 hs10 (by norm_num)
  have hS10 : (2711266057/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3256270407/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (393766223/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (263331587/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (13640427259308203309/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (13640427259308203309/409600000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1977503/1048576) (1994593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3879/2048) (8545/1048576) (by norm_num) hx11
  have hc11r : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549545409/5000000000) := cos_encl2 _ (3879/2048) (isub (-1626869103/5000000000) (-1549545409/5000000000) (imul_py (-3176467249/10000000000) (-127054471/400000000) pt128.1 hd11.1 (by norm_num)) (imul_px (-77270957/10000000000) (77270957/10000000000) pt128.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (475398841/500000000) := sin_encl2 _ (3879/2048) (iadd (4727945487/5000000000) (475398841/500000000) (imul_nn (9481776473/10000000000) (9482091321/10000000000) pt128.2 hd11.1 (by norm_num)) (imul_nx (-25885499/10000000000) (25885499/10000000000) pt128.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1549545409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (475398841/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-17209383/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-3142033/39062500) := imul_px (-17209383/200000000) (-3142033/39062500) hp11 hc11 (by norm_num)
  have hi11 : (2454250343/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (502887461/2000000000) := imul_nn (2454250343/10000000000) (502887461/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1850796907/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2451909959/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3241782789/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (95777381/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12r : (28270782954627415751/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (28270782954627415751/819200000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3244611/1048576) (3261885/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3177/1024) (8637/1048576) (by norm_num) hx12
  have hc12r : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988820099/10000000000) := cos_encl2 _ (3177/1024) (isub (-9995591037/10000000000) (-9988820099/10000000000) (imul_py (-1998475011/2000000000) (-9992036081/10000000000) pt129.1 hd12.1 (by norm_num)) (imul_px (-1607991/5000000000) (1607991/5000000000) pt129.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472742691/10000000000) := sin_encl2 _ (3177/1024) (iadd (61623471/2000000000) (472742691/10000000000) (imul_nn (1952117/50000000) (195218323/5000000000) pt129.2 hd12.1 (by norm_num)) (imul_nx (-16461209/2000000000) (16461209/2000000000) pt129.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9988820099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (472742691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2518838639/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-123436757/500000000) := imul_px (-2518838639/10000000000) (-123436757/500000000) hp12 hc12 (by norm_num)
  have hi12 : (1523023/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (5956439/500000000) := imul_nn (1523023/200000000) (5956439/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-167010433/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-16825181/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3317933939/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (197511201/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp89 rp90 h1 h2
  have hx13r : (29181428839829234823/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (29181428839829234823/819200000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4410165/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8631/2048) (8907/1048576) (by norm_num) hx13
  have hc13r : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-940438223/2000000000) := cos_encl2 _ (8631/2048) (isub (-4851613681/10000000000) (-940438223/2000000000) (imul_py (-4776988569/10000000000) (-4776816227/10000000000) pt130.1 hd13.1 (by norm_num)) (imul_nx (-9328139/1250000000) (9328139/1250000000) pt130.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8744342001/10000000000) := sin_encl2 _ (8631/2048) (iadd (-1765162807/2000000000) (-8744342001/10000000000) (imul_py (-2196309123/2500000000) (-1098114943/1250000000) pt130.2 hd13.1 (by norm_num)) (imul_nx (-40577543/10000000000) (40577543/10000000000) pt130.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-940438223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8744342001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-292372183/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1110981699/10000000000) := imul_px (-292372183/2500000000) (-1110981699/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2127475669/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1033008197/5000000000) := imul_px (-2127475669/10000000000) (-1033008197/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-57422827/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-7048793/62500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (119045827/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (942103813/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (375306940487776483/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (375306940487776483/10240000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5489043/1048576) (5507693/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10739/2048) (9325/1048576) (by norm_num) hx14
  have hc14r : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142902451/10000000000) := cos_encl2 _ (10739/2048) (isub (2494678371/5000000000) (5142902451/10000000000) (imul_nn (5066029429/10000000000) (1266557441/2500000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-76672687/10000000000) (76672687/10000000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2144070531/2500000000) := sin_encl2 _ (10739/2048) (iadd (-8666731147/10000000000) (-2144070531/2500000000) (imul_py (-8621677099/10000000000) (-2155334043/2500000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-1407939/312500000) (1407939/312500000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5142902451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2144070531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (226139943/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (5948887/50000000) := imul_nn (226139943/2000000000) (5948887/50000000) hp14 hc14 (by norm_num)
  have hi14 : (-2004992501/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1943577149/10000000000) := imul_px (-2004992501/10000000000) (-1943577149/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-706830749/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1549263/250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-814534231/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-59369523/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp93 rp94 h1 h2
  have hx15r : (30809487137929160167/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (30809487137929160167/819200000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3246983/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6351/1024) (4729/524288) (by norm_num) hx15
  have hc15r : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987242251/5000000000) := cos_encl2 _ (6351/1024) (isub (9959476231/10000000000) (4987242251/5000000000) (imul_nn (9966777639/10000000000) (4983591547/5000000000) pt132.1 hd15.1 (by norm_num)) (imul_nx (-228169/312500000) (228169/312500000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719546599/10000000000) := sin_encl2 _ (6351/1024) (iadd (-899384557/10000000000) (-719546599/10000000000) (imul_py (-809482043/10000000000) (-809449113/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-44951257/5000000000) (44951257/5000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4987242251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-719546599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2171125399/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1110446603/5000000000) := imul_nn (2171125399/10000000000) (1110446603/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-40050933/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-78429119/5000000000) := imul_px (-40050933/2000000000) (-78429119/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (29285893/200000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1141431863/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-31712153/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-216227761/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (15771870946455652717/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (15771870946455652717/409600000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (845301/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (835/1024) (9739/1048576) (by norm_num) hx16
  have hc16r : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6923173669/10000000000) := cos_encl2 _ (835/1024) (isub (1696910837/2500000000) (6923173669/10000000000) (imul_nn (6855260661/10000000000) (1713889089/2500000000) pt133.1 hd16.1 (by norm_num)) (imul_px (-67617313/10000000000) (67617313/10000000000) pt133.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835968919/2500000000) := sin_encl2 _ (835/1024) (iadd (7216215123/10000000000) (1835968919/2500000000) (imul_nn (3639944197/5000000000) (1456040481/2000000000) pt133.2 hd16.1 (by norm_num)) (imul_px (-63673271/10000000000) (63673271/10000000000) pt133.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6923173669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1835968919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (28538507/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (46477761/312500000) := imul_nn (28538507/200000000) (46477761/312500000) hp16 hc16 (by norm_num)
  have hi16 : (1517021411/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (197208341/1250000000) := imul_nn (1517021411/10000000000) (197208341/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (144561/500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1885076039/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (100446503/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1361438967/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp97 rp98 h1 h2
  have hx17r : (8058367053829218763/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (8058367053829218763/204800000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1728433/1048576) (1748047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3395/2048) (9807/1048576) (by norm_num) hx17
  have hc17r : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774879417/10000000000) := cos_encl2 _ (3395/2048) (isub (-240316233/2500000000) (-774879417/10000000000) (imul_py (-868091159/10000000000) (-86805319/1000000000) pt134.1 hd17.1 (by norm_num)) (imul_px (-93173773/10000000000) (93173773/10000000000) pt134.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246296077/1250000000) := sin_encl2 _ (3395/2048) (iadd (1244211867/1250000000) (1246296077/1250000000) (imul_nn (9961813919/10000000000) (9962249633/10000000000) pt134.2 hd17.1 (by norm_num)) (imul_nx (-8118983/10000000000) (8118983/10000000000) pt134.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-774879417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1246296077/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-39935463/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-19679603/1250000000) := imul_px (-39935463/2000000000) (-19679603/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (40447019/200000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2071079849/10000000000) := imul_nn (40447019/200000000) (2071079849/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (538308537/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1806357627/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (504916693/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (107266213/312500000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp137 rp138 h1 h2
  have hx18r : (4110469936196745431/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (4110469936196745431/102400000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2560689/1048576) (2580815/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5021/2048) (10063/1048576) (by norm_num) hx18
  have hc18r : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-306058091/400000000) := cos_encl2 _ (5021/2048) (isub (-7773972173/10000000000) (-306058091/400000000) (imul_py (-1928222453/2500000000) (-1928133659/2500000000) pt135.1 hd18.1 (by norm_num)) (imul_px (-61082361/10000000000) (61082361/10000000000) pt135.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438870449/10000000000) := sin_encl2 _ (5021/2048) (iadd (1258107769/2000000000) (6438870449/10000000000) (imul_nn (6364558097/10000000000) (6364851197/10000000000) pt135.2 hd18.1 (by norm_num)) (imul_nx (-18504813/2500000000) (18504813/2500000000) pt135.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-306058091/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6438870449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1564441599/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-301080611/2000000000) := imul_px (-1564441599/10000000000) (-301080611/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (1237646927/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (25915289/200000000) := imul_nn (1237646927/10000000000) (25915289/200000000) hp18 hs18 (by norm_num)
  have hS18 : (563550543/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2107312199/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (470278799/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2364141633/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp139 rp140 h1 h2
  have hx19r : (33498882265965882123/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (33498882265965882123/819200000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1673935/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6559/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4987437071/5000000000) := cos_encl2 _ (6559/2048) (isub (-4993694273/5000000000) (-4987437071/5000000000) (imul_py (-1247671737/1250000000) (-1247611099/1250000000) pt136.1 hd19.1 (by norm_num)) (imul_nx (-120293/200000000) (120293/200000000) pt136.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102324947/2000000000) := sin_encl2 _ (6559/2048) (iadd (-44279301/625000000) (-102324947/2000000000) (imul_py (-610061601/10000000000) (-12200639/200000000) pt136.2 hd19.1 (by norm_num)) (imul_nx (-19681443/2000000000) (19681443/2000000000) pt136.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4987437071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-102324947/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-975244893/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-95187119/500000000) := imul_px (-975244893/5000000000) (-95187119/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-34590153/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-97645511/10000000000) := imul_px (-34590153/2500000000) (-97645511/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-8233887/100000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (203569819/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (181193489/500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (926127551/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-45326093/5000000000) (366665281/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (5032808409/1000000000) (12868108199/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-18529652967/5000000000) (-1808555261/500000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1317812597/1000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (445876579/156250000) := iadd (1317812597/1000000000) (445876579/156250000) (iadd (1569919747/312500000) (16176801569/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1430075003/1250000000) (707126803/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-515520219/2500000000) (-396360757/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-657212907/2500000000) (-1855264709/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-7999892287/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1879859929/2500000000) := isub (-7999892287/10000000000) (1879859929/2500000000) (isub (-2463789249/2500000000) (611323511/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (832887291/10000000000) (868577483/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-240306981/1250000000) (-42377967/312500000) hT hi19 (by norm_num)
  have hY := iadd (-1089568557/10000000000) (-487517461/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5420228257/2000000000) (-26439058907/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (42719911/10000000000) (61613711/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-6790688749/2500000000) (-13240889409/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-966542434693/5000000000) (-482793845087/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (949370861/625000000) (17368164063/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (183823020739/5000000000) (377046229321/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-240306981/10000000000) (-37080721/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (367405734497/10000000000) (376897906437/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3387642661/10000000000) (-2891772067/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (4714265171/2500000000) (13373140279/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-30133923219/10000000000) (-21748832751/10000000000) g3 g4 (by norm_num)
  have hPR2 : (187916417/125000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (30733946329/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (638603849/1250000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (21005427597/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (187916417/125000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (638603849/1250000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (71/128) (9/16) (3557/256) (3276511/16777216) (187916417/125000000) (638603849/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp142 rp143 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt141.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt141.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt141.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt141.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6711487501/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1326119171/2000000000) := imul_px (-6711487501/10000000000) (-1326119171/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-15008907/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-222180323/2500000000) := imul_px (-15008907/156250000) (-222180323/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3288512499/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (673880829/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-15008907/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-222180323/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp145 rp146 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt144.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt144.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt144.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt144.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4611356199/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4491740041/10000000000) := imul_px (-4611356199/10000000000) (-4491740041/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (548807569/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1429702309/5000000000) := imul_nn (548807569/2000000000) (1429702309/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-13228437/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-140291987/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1783467797/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (985341663/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp148 rp149 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt147.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt147.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt147.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt147.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (430623559/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4423786019/10000000000) := imul_nn (430623559/1000000000) (4423786019/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (590033031/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (80474013/625000000) := imul_nn (590033031/5000000000) (80474013/625000000) hp4 hs4 (by norm_num)
  have hS4 : (298339189/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3301450123/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2963533859/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1629133767/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp151 rp152 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt150.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt150.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt150.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt150.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3962875007/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1923165957/5000000000) := imul_px (-3962875007/10000000000) (-1923165957/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-111664441/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-393936979/5000000000) := imul_px (-111664441/1250000000) (-393936979/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-979483117/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-544881791/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2070218331/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (308799197/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp154 rp155 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt153.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt153.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt153.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt153.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (16159549/50000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3359201577/10000000000) := imul_nn (16159549/50000000) (3359201577/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-301718459/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1388755741/10000000000) := imul_px (-301718459/2000000000) (-1388755741/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2252426683/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1407159893/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (140406509/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (216327567/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp157 rp158 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt156.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt156.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt156.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt156.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-257494843/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-20839951/500000000) := imul_px (-257494843/5000000000) (-20839951/500000000) hp7 hc7 (by norm_num)
  have hi7 : (641586189/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3319401063/10000000000) := imul_nn (641586189/2000000000) (3319401063/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1737436997/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1198760383/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3769556981/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2200519449/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp160 rp161 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt159.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt159.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt159.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt159.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2860794639/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2735570487/10000000000) := imul_px (-2860794639/10000000000) (-2735570487/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-160727779/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1168171743/10000000000) := imul_px (-160727779/1250000000) (-1168171743/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-561678821/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-338049721/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2483734749/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (646573431/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp163 rp164 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt162.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt162.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt162.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt162.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1226520653/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1345787939/10000000000) := imul_nn (1226520653/10000000000) (1345787939/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-40843203/156250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-622081449/2500000000) := imul_px (-40843203/156250000) (-622081449/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (103163011/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (503869109/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-130230243/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (744541359/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp166 rp167 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt165.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt165.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt165.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt165.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (493538801/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (80847867/312500000) := imul_nn (493538801/2000000000) (80847867/312500000) hp10 hc10 (by norm_num)
  have hi10 : (866725049/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (97740057/1000000000) := imul_nn (866725049/10000000000) (97740057/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (321357127/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1797434981/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (368247403/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1721941929/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp169 rp170 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt168.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt168.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt168.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt168.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-56798117/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-194514489/10000000000) := imul_px (-56798117/2000000000) (-194514489/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (310627377/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2587932821/10000000000) := imul_nn (310627377/1250000000) (2587932821/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2286866431/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3400355473/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1610756911/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17239499/40000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp172 rp173 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt171.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt171.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt171.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt171.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-477724761/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1137865627/5000000000) := imul_px (-477724761/2000000000) (-1137865627/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (305839689/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (89381171/1250000000) := imul_nn (305839689/5000000000) (89381171/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-50878687/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1124624219/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (9582983/25000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2512462059/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp175 rp176 h1 h2
  have hx13r : (905427123183591447/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7250342348739050881/204800000000000000) := imul_nn (905427123183591447/25600000000000000) (7250342348739050881/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (259019/65536) (261237/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (8129/2048) (1109/65536) (by norm_num) hx13
  have hc13r : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265621611/400000000) := cos_encl2 _ (8129/2048) (isub (-3445358019/5000000000) (-265621611/400000000) (imul_py (-6766112533/10000000000) (-338257189/500000000) pt174.1 hd13.1 (by norm_num)) (imul_nx (-24920701/2000000000) (24920701/2000000000) pt174.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7247853777/10000000000) := sin_encl2 _ (8129/2048) (iadd (-7477900323/10000000000) (-7247853777/10000000000) (imul_py (-3681702093/5000000000) (-3681174957/5000000000) pt174.2 hd13.1 (by norm_num)) (imul_nx (-114496137/10000000000) (114496137/10000000000) pt174.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-265621611/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7247853777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-407016053/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-301463427/2000000000) := imul_px (-407016053/2500000000) (-301463427/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-883398897/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-41129237/250000000) := imul_px (-883398897/5000000000) (-41129237/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-864910793/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-95673229/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1033197703/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1689877319/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp178 rp179 h1 h2
  have hx14r : (11644840466923187/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9324779192032471073/256000000000000000) := imul_nn (11644840466923187/320000000000000) (9324779192032471073/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5215823/1048576) (5252529/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10223/2048) (18353/1048576) (by norm_num) hx14
  have hc14r : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2925171627/10000000000) := cos_encl2 _ (10223/2048) (isub (2588259759/10000000000) (2925171627/10000000000) (imul_nn (689126137/2500000000) (1378463419/5000000000) pt177.1 hd14.1 (by norm_num)) (imul_nx (-168244789/10000000000) (168244789/10000000000) pt177.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9562732017/10000000000) := sin_encl2 _ (10223/2048) (iadd (-9660712189/10000000000) (-9562732017/10000000000) (imul_py (-2403114573/2500000000) (-4805492957/5000000000) pt177.2 hd14.1 (by norm_num)) (imul_px (-48253897/10000000000) (48253897/10000000000) pt177.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2925171627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9562732017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (562862499/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (16572753/250000000) := imul_nn (562862499/10000000000) (16572753/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-136833507/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2079583869/10000000000) := imul_px (-136833507/625000000) (-2079583869/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1166959087/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (70054301/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-61470353/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1300170769/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp181 rp182 h1 h2
  have hx15r : (955941720988748663/25600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299017402478833753/8000000000000000) := imul_nn (955941720988748663/25600000000000000) (299017402478833753/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3106649/524288) (3125415/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (3043/512) (9383/524288) (by norm_num) hx15
  have hc15r : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9487780663/10000000000) := cos_encl2 _ (3043/512) (isub (9366963481/10000000000) (9487780663/10000000000) (imul_nn (9426617137/10000000000) (9428127007/10000000000) pt180.1 hd15.1 (by norm_num)) (imul_nx (-7456707/1250000000) (7456707/1250000000) pt180.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1581982063/5000000000) := sin_encl2 _ (3043/512) (iadd (-14007847/40000000) (-1581982063/5000000000) (imul_py (-3333229839/10000000000) (-3332696037/10000000000) pt180.2 hd15.1 (by norm_num)) (imul_px (-168731911/10000000000) (168731911/10000000000) pt180.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9487780663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1581982063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (978680149/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (517075127/2500000000) := imul_nn (978680149/5000000000) (517075127/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-763414493/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-661155323/10000000000) := imul_px (-763414493/10000000000) (-661155323/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (790401211/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (146782357/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-886355199/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (319507723/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16r : (489361909475155613/12800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19593191352894297123/512000000000000000) := imul_nn (489361909475155613/12800000000000000) (19593191352894297123/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (558139/1048576) (596933/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (141/256) (19397/1048576) (by norm_num) hx16
  have hc16r : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4308985593/5000000000) := cos_encl2 _ (141/256) (isub (842288913/1000000000) (4308985593/5000000000) (imul_nn (851970119/1000000000) (4260579563/5000000000) pt183.1 hd16.1 (by norm_num)) (imul_px (-4840603/500000000) (4840603/500000000) pt183.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5391159029/10000000000) := sin_encl2 _ (141/256) (iadd (2537503809/5000000000) (5391159029/10000000000) (imul_nn (1046527121/2000000000) (2616765521/5000000000) pt183.2 hd16.1 (by norm_num)) (imul_px (-157627987/10000000000) (157627987/10000000000) pt183.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4308985593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5391159029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (847810837/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1811706709/10000000000) := imul_nn (847810837/5000000000) (1811706709/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (510827863/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (283338119/2500000000) := imul_nn (510827863/5000000000) (283338119/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (497204577/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4160224421/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (135300527/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (886183961/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp187 rp188 h1 h2
  have hx17r : (250031077612878107/6400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80086441596462356637/2048000000000000000) := imul_nn (250031077612878107/6400000000000000) (80086441596462356637/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1434277/1048576) (1473883/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (355/256) (19803/1048576) (by norm_num) hx17
  have hc17r : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2016063219/10000000000) := cos_encl2 _ (355/256) (isub (1644405803/10000000000) (2016063219/10000000000) (imul_nn (18300713/100000000) (915198861/5000000000) pt186.1 hd17.1 (by norm_num)) (imul_px (-185665497/10000000000) (185665497/10000000000) pt186.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9865623273/10000000000) := sin_encl2 _ (355/256) (iadd (4897366851/5000000000) (9865623273/10000000000) (imul_nn (1965860377/2000000000) (983105509/1000000000) pt186.2 hd17.1 (by norm_num)) (imul_px (-34568183/10000000000) (34568183/10000000000) pt186.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2016063219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9865623273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (319635753/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (81923213/2000000000) := imul_nn (319635753/10000000000) (81923213/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (118992339/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (501114963/2500000000) := imul_nn (118992339/625000000) (501114963/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1402829319/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2284920243/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2039177951/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1888413887/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1999305213/10000000000) (-1183637237/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (14059176107/5000000000) (52128706391/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (5433807801/10000000000) (1392694621/2000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (15776427401/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (57908542259/10000000000) := iadd (15776427401/5000000000) (57908542259/10000000000) (iadd (26119047001/10000000000) (25472534577/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38687402313/10000000000) (63074062997/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-206545269/1250000000) (-430139099/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (2022869763/625000000) (8518954371/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (5471863027/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (32360508941/10000000000) := isub (5471863027/10000000000) (32360508941/10000000000) (isub (39547680511/10000000000) (64726425149/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-179207029/10000000000) (-134846333/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (26252684791/10000000000) (27666048163/10000000000) hT hi17 (by norm_num)
  have hY := iadd (13036738881/5000000000) (2753120183/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (35259819/80000000) (2826810867/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-438475593/5000000000) (-50199893/625000000) hM hi17 (by norm_num)
  have hYI := isub (5210675663/10000000000) (163264323/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4768873173/25000000) (-475938873291/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1765/1024) (10783004761/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-15627256509/2000000000) (-30425416029/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1640792799/5000000000) (2161410013/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-74854696947/10000000000) (-220812547/39062500) g1 g2 (by norm_num)
  have g3 := imul_nn (550934671/10000000000) (220844599/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-382360592583/10000000000) (-14498068417/400000000) hw hi17 (by norm_num)
  have hZI := isub (45375330637/1250000000) (383243970979/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8710159549/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (69679227/15625000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3986001297/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (31633818027/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8710159549/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3986001297/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (9/16) (37/64) (28267/2048) (3408731/16777216) (8710159549/5000000000) (3986001297/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp142 rp143 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt189.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt189.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt189.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt189.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3351501011/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-331067713/500000000) := imul_px (-3351501011/5000000000) (-331067713/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-25591133/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-949352297/10000000000) := imul_px (-25591133/250000000) (-949352297/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1648498989/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (168932287/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-25591133/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-949352297/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp145 rp146 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt190.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt190.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt190.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt190.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2325275717/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4530959447/10000000000) := imul_px (-2325275717/5000000000) (-4530959447/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (53587337/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (349328711/1250000000) := imul_nn (53587337/200000000) (349328711/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-84597091/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1152313707/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (165572153/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1845277391/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp148 rp149 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt191.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt191.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt191.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt191.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4282779129/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1100317579/2500000000) := imul_nn (4282779129/10000000000) (1100317579/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1965781/15625000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (683424933/5000000000) := imul_nn (1965781/15625000) (683424933/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2929225673/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3248956609/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (291382137/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3212127257/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp151 rp152 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt192.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt192.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt192.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt192.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3944517921/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-478352177/1250000000) := imul_px (-3944517921/10000000000) (-478352177/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-977491859/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-435527453/5000000000) := imul_px (-977491859/10000000000) (-435527453/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-126911531/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-577860807/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1936329511/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2341072351/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp154 rp155 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt193.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt193.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt193.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt193.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3265653987/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3391495733/10000000000) := imul_nn (3265653987/10000000000) (3391495733/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-714829829/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1312436251/10000000000) := imul_px (-714829829/5000000000) (-1312436251/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2250361739/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1406817463/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (506669853/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10286361/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp157 rp158 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt194.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt194.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt194.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt194.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-299702261/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-497807001/10000000000) := imul_px (-299702261/5000000000) (-497807001/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (99815823/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3307525797/10000000000) := imul_nn (99815823/312500000) (3307525797/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1650957217/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (92633117/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3700776189/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4336161897/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp160 rp161 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt195.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt195.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt195.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt195.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2826635523/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2700613229/10000000000) := imul_px (-2826635523/10000000000) (-2700613229/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-85150773/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-77727217/625000000) := imul_px (-85150773/625000000) (-77727217/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-587839153/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-48098163/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2338363821/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (123701057/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp163 rp164 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt196.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt196.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt196.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt196.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (325051199/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (284083103/2000000000) := imul_nn (325051199/2500000000) (284083103/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2575526871/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1224649511/5000000000) := imul_px (-2575526871/10000000000) (-1224649511/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (12452649/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1035630211/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4743261/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (643227403/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp166 rp167 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt197.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt197.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt197.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt197.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2437942859/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (639707851/2500000000) := imul_nn (2437942859/10000000000) (639707851/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (470828151/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1054603379/10000000000) := imul_nn (470828151/5000000000) (1054603379/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2562469349/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (718892323/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (176123313/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (848915391/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp169 rp170 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt198.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt198.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt198.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt198.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-365747683/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-273487921/10000000000) := imul_px (-365747683/10000000000) (-273487921/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2475084983/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (258022313/1000000000) := imul_nn (2475084983/10000000000) (258022313/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1098360833/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1660486847/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (635915647/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (534756739/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp172 rp173 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt199.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt199.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt199.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt199.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2408395789/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2297332539/10000000000) := imul_px (-2408395789/10000000000) (-2297332539/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (53517239/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (127201487/2000000000) := imul_nn (53517239/1000000000) (127201487/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-211674123/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (204728231/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5943601/16000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4914061347/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp175 rp176 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt200.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt200.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt200.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt200.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-392409473/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-22642317/156250000) := imul_px (-392409473/2500000000) (-22642317/156250000) hp13 hc13 (by norm_num)
  have hi13 : (-1818816083/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1696755703/10000000000) := imul_px (-1818816083/10000000000) (-1696755703/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-356262403/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-425467133/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (947967271/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (804326411/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp178 rp179 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt201.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt201.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt201.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt201.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (127098981/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (184367451/2500000000) := imul_nn (127098981/2000000000) (184367451/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-433526367/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1028171959/5000000000) := imul_px (-433526367/2000000000) (-1028171959/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-114581711/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (312002671/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-271697293/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (580480863/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp181 rp182 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt202.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt202.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt202.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt202.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (247769219/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2091608211/10000000000) := imul_nn (247769219/1250000000) (2091608211/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-34513373/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-589977753/10000000000) := imul_px (-34513373/500000000) (-589977753/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (418168321/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1201805441/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-961964753/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (570983973/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16r : (39186382705762673407/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9805953163384710843/256000000000000000) := imul_nn (39186382705762673407/1024000000000000000) (9805953163384710843/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (596039/1048576) (634809/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (601/1024) (19385/1048576) (by norm_num) hx16
  have hc16r : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8428915947/10000000000) := cos_encl2 _ (601/1024) (isub (4111366741/5000000000) (8428915947/10000000000) (imul_nn (8325113277/10000000000) (1040817019/1250000000) pt203.1 hd16.1 (by norm_num)) (imul_px (-20475959/2000000000) (20475959/2000000000) pt203.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5691873949/10000000000) := sin_encl2 _ (601/1024) (iadd (5383062641/10000000000) (5691873949/10000000000) (imul_nn (5536995121/10000000000) (5537941469/10000000000) pt203.2 hd16.1 (by norm_num)) (imul_px (-481039/31250000) (481039/31250000) pt203.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8428915947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5691873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (827664053/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1771962709/10000000000) := imul_nn (827664053/5000000000) (1771962709/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (270917661/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1196570051/10000000000) := imul_nn (270917661/2500000000) (1196570051/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (622916187/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4175573591/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (121705891/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (220944253/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp187 rp188 h1 h2
  have hx17r : (20021610399102621673/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40081469178375949317/1024000000000000000) := imul_nn (20021610399102621673/512000000000000000) (40081469178375949317/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1473869/1048576) (1513139/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2917/2048) (19635/1048576) (by norm_num) hx17
  have hc17r : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (822407629/5000000000) := cos_encl2 _ (2917/2048) (isub (1274062071/10000000000) (822407629/5000000000) (imul_nn (729655359/5000000000) (1459566611/10000000000) pt204.1 hd17.1 (by norm_num)) (imul_px (-185248647/10000000000) (185248647/10000000000) pt204.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920240813/10000000000) := sin_encl2 _ (2917/2048) (iadd (493192223/500000000) (9920240813/10000000000) (imul_nn (4945587711/5000000000) (9892909851/10000000000) pt204.2 hd17.1 (by norm_num)) (imul_px (-13665481/5000000000) (13665481/5000000000) pt204.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (822407629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9920240813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (49529841/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (66837463/2000000000) := imul_nn (49529841/2000000000) (66837463/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (479327753/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (503889209/2500000000) := imul_nn (479327753/2500000000) (503889209/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2739313953/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2254880453/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2039016903/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (189155543/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp206 rp207 h1 h2
  have hx18r : (10212767310053037101/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2044504462948485391/51200000000000000) := imul_nn (10212767310053037101/256000000000000000) (2044504462948485391/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (575179/262144) (585269/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (4533/2048) (5045/262144) (by norm_num) hx18
  have hc18r : (-6146716417/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-182421009/312500000) := cos_encl2 _ (4533/2048) (isub (-6146716417/10000000000) (-182421009/312500000) (imul_py (-1498162309/2500000000) (-5991539469/10000000000) pt205.1 hd18.1 (by norm_num)) (imul_px (-154067181/10000000000) (154067181/10000000000) pt205.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7888695857/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8120837221/10000000000) := sin_encl2 _ (4533/2048) (iadd (7888695857/10000000000) (8120837221/10000000000) (imul_nn (8004025277/10000000000) (8005507801/10000000000) pt205.2 hd18.1 (by norm_num)) (imul_nx (-5766471/500000000) (5766471/500000000) pt205.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6146716417/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-182421009/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7888695857/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8120837221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-302338019/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1097792171/10000000000) := imul_px (-302338019/2500000000) (-1097792171/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1483544267/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (798877863/5000000000) := imul_nn (1483544267/10000000000) (798877863/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1529961877/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (682393747/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (352256117/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2690433293/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp209 rp210 h1 h2
  have hx19r : (83230456624071160233/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5206872279785037799/128000000000000000) := imul_nn (83230456624071160233/2048000000000000000) (5206872279785037799/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3083165/1048576) (3124323/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3031/1024) (20579/1048576) (by norm_num) hx19
  have hc19r : (-1974190667/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4899078833/5000000000) := cos_encl2 _ (3031/1024) (isub (-1974190667/2000000000) (-4899078833/5000000000) (imul_py (-4917751289/5000000000) (-9833608423/10000000000) pt208.1 hd19.1 (by norm_num)) (imul_px (-35450757/10000000000) (35450757/10000000000) pt208.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1612970739/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999375147/10000000000) := sin_encl2 _ (3031/1024) (iadd (1612970739/10000000000) (1999375147/10000000000) (imul_nn (902999503/5000000000) (2822417/15625000) pt208.2 hd19.1 (by norm_num)) (imul_nx (-193028267/10000000000) (193028267/10000000000) pt208.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1974190667/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4899078833/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1612970739/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1999375147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-376782329/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-223241391/1250000000) := imul_px (-376782329/2000000000) (-223241391/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (146999811/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (38158889/1000000000) := imul_nn (146999811/5000000000) (38158889/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-44243721/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1626037607/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (477070099/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1440613869/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-355695727/5000000000) (4839157/312500000) hM hS19 (by norm_num)
  have e2 := imul_nn (26338555641/5000000000) (79610798457/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-7158864251/2000000000) (-4241586429/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (16171398573/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (45832960049/10000000000) := iadd (16171398573/10000000000) (45832960049/10000000000) (iadd (12991429957/2500000000) (79765651481/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4889968133/10000000000) (22464408229/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2521074271/10000000000) (-50315987/312500000) hM hI19 (by norm_num)
  have f3 := icmul (2792996409/5000000000) (725018891/1000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-10530045459/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (9699744841/5000000000) := isub (-10530045459/10000000000) (9699744841/5000000000) (isub (-3279856549/10000000000) (9994193/4000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (376719847/5000000000) (164842269/2000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (2028927567/5000000000) (65897681/125000000) hT hi19 (by norm_num)
  have hY := iadd (1202823707/2500000000) (243841033/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26027048869/10000000000) (-4929972187/2000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-8347257/500000000) (-12403109/1000000000) hM hi19 (by norm_num)
  have hYI := isub (-25903017779/10000000000) (-4896583159/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-955595135689/5000000000) (-1907393019199/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17252807617/10000000000) (21586608887/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (340647256631/10000000000) (180025680403/5000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (507231891/10000000000) (823721013/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (170577244261/5000000000) (360875081819/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2033363193/5000000000) (-385154077/1250000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-4558056089/625000000) (-7009660333/1250000000) hw hi19 (by norm_num)
  have hZI := isub (26005278139/5000000000) (8730958101/1250000000) g3 g4 (by norm_num)
  have hPR2 : (3654919319/2500000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (22505049041/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (121220557/625000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (1632867399/500000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3654919319/2500000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (121220557/625000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (9/16) (37/64) (14147/1024) (200125/1048576) (3654919319/2500000000) (121220557/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_H_c30
end EM

#print axioms EM.RB2_H_c30.tile0
#print axioms EM.RB2_H_c30.tile1
#print axioms EM.RB2_H_c30.tile2
#print axioms EM.RB2_H_c30.tile3
#print axioms EM.RB2_H_c30.tile4
#print axioms EM.RB2_H_c30.tile5
#print axioms EM.RB2_H_c30.tile6
#print axioms EM.RB2_H_c30.tile7
#print axioms EM.RB2_H_c30.tile8
#print axioms EM.RB2_H_c30.tile9
