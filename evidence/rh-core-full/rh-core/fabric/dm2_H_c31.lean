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
namespace RB2_H_c31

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

theorem pt0 : ((-4952668733/5000000000) ≤ Real.cos (1679/512) ∧ Real.cos (1679/512) ≤ (-1981067493/2000000000)) ∧ ((-1372694323/10000000000) ≤ Real.sin (1679/512) ∧ Real.sin (1679/512) ≤ (-686347161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2129022723/2500000000) ≤ Real.cos (663/256) ∧ Real.cos (663/256) ≤ (-8516090891/10000000000)) ∧ ((131044353/250000000) ≤ Real.sin (663/256) ∧ Real.sin (663/256) ≤ (5241774121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9623190511/10000000000) ≤ Real.cos (141/512) ∧ Real.cos (141/512) ≤ (601449407/625000000)) ∧ ((543845727/2000000000) ≤ Real.sin (141/512) ∧ Real.sin (141/512) ≤ (679807159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9155010773/10000000000) ≤ Real.cos (3005/512) ∧ Real.cos (3005/512) ≤ (4577505387/5000000000)) ∧ ((-4023155197/10000000000) ≤ Real.sin (3005/512) ∧ Real.sin (3005/512) ≤ (-1005788799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9158827981/10000000000) ≤ Real.cos (455/128) ∧ Real.cos (455/128) ≤ (-457941399/500000000)) ∧ ((-2007228813/5000000000) ≤ Real.sin (455/128) ∧ Real.sin (455/128) ≤ (-32115661/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((4500400959/10000000000) ≤ Real.cos (10607/2048) ∧ Real.cos (10607/2048) ≤ (14063753/31250000)) ∧ ((-4465041747/5000000000) ≤ Real.sin (10607/2048) ∧ Real.sin (10607/2048) ≤ (-8930083493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9174869/9765625) ≤ Real.cos (179/512) ∧ Real.cos (179/512) ≤ (9395065857/10000000000)) ∧ ((856327097/2500000000) ≤ Real.sin (179/512) ∧ Real.sin (179/512) ≤ (3425308389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-468085831/5000000000) ≤ Real.cos (3409/2048) ∧ Real.cos (3409/2048) ≤ (-936171661/10000000000)) ∧ ((4978041347/5000000000) ≤ Real.sin (3409/2048) ∧ Real.sin (3409/2048) ≤ (1991216539/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1923844259/2000000000) ≤ Real.cos (5867/2048) ∧ Real.cos (5867/2048) ≤ (-4809610647/5000000000)) ∧ ((2733236487/10000000000) ≤ Real.sin (5867/2048) ∧ Real.sin (5867/2048) ≤ (341654561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 38 64 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 37 64 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 38 64 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 37 64 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((2756926837/10000000000) ≤ Real.cos (10223/2048) ∧ Real.cos (10223/2048) ≤ (1378463419/5000000000)) ∧ ((-2403114573/2500000000) ≤ Real.sin (10223/2048) ∧ Real.sin (10223/2048) ≤ (-9612458291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 38 64 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 37 64 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4714063503/5000000000) ≤ Real.cos (3043/512) ∧ Real.cos (3043/512) ≤ (9428127007/10000000000)) ∧ ((-3333229839/10000000000) ≤ Real.sin (3043/512) ∧ Real.sin (3043/512) ≤ (-1666614919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 38 64 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 37 64 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4946088211/5000000000) ≤ Real.cos (6735/2048) ∧ Real.cos (6735/2048) ≤ (-9892176421/10000000000)) ∧ ((-5720817/39062500) ≤ Real.sin (6735/2048) ∧ Real.sin (6735/2048) ≤ (-1464529151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((1196562007/1250000000) ≤ Real.cos (601/2048) ∧ Real.cos (601/2048) ≤ (9572496057/10000000000)) ∧ ((180789493/625000000) ≤ Real.sin (601/2048) ∧ Real.sin (601/2048) ≤ (2892631889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((9246780457/10000000000) ≤ Real.cos (3017/512) ∧ Real.cos (3017/512) ≤ (4623390229/5000000000)) ∧ ((-1903749667/5000000000) ≤ Real.sin (3017/512) ∧ Real.sin (3017/512) ≤ (-3807499333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-831107633/5000000000) ≤ Real.cos (3559/2048) ∧ Real.cos (3559/2048) ≤ (-332443053/2000000000)) ∧ ((4930442181/5000000000) ≤ Real.sin (3559/2048) ∧ Real.sin (3559/2048) ≤ (9860884363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((95201117/200000000) ≤ Real.cos (10667/2048) ∧ Real.cos (10667/2048) ≤ (4760055851/10000000000)) ∧ ((-1099302821/1250000000) ≤ Real.sin (10667/2048) ∧ Real.sin (10667/2048) ≤ (-8794422567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-250327219/2000000000) ≤ Real.cos (1737/1024) ∧ Real.cos (1737/1024) ≤ (-625818047/5000000000)) ∧ ((198427223/200000000) ≤ Real.sin (1737/1024) ∧ Real.sin (1737/1024) ≤ (9921361151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-9704654757/10000000000) ≤ Real.cos (5935/2048) ∧ Real.cos (5935/2048) ≤ (-2426163689/2500000000)) ∧ ((96496019/400000000) ≤ Real.sin (5935/2048) ∧ Real.sin (5935/2048) ≤ (603100119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-6514236241/10000000000) ≤ Real.cos (4099/1024) ∧ Real.cos (4099/1024) ≤ (-81427953/125000000)) ∧ ((-7587142163/10000000000) ≤ Real.sin (4099/1024) ∧ Real.sin (4099/1024) ≤ (-3793571081/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((4770462263/5000000000) ≤ Real.cos (12245/2048) ∧ Real.cos (12245/2048) ≤ (9540924527/10000000000)) ∧ ((-599024513/2000000000) ≤ Real.sin (12245/2048) ∧ Real.sin (12245/2048) ≤ (-748780641/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((8326536151/10000000000) ≤ Real.cos (601/1024) ∧ Real.cos (601/1024) ≤ (1040817019/1250000000)) ∧ ((1384485367/2500000000) ≤ Real.sin (601/1024) ∧ Real.sin (601/1024) ≤ (5537941469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 38 64 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 37 64 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((145956661/1000000000) ≤ Real.cos (2917/2048) ∧ Real.cos (2917/2048) ≤ (1459566611/10000000000)) ∧ ((197858197/200000000) ≤ Real.sin (2917/2048) ∧ Real.sin (2917/2048) ≤ (9892909851/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 38 64 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 37 64 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 37 64 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 36 64 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 37 64 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 36 64 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((4820800637/5000000000) ≤ Real.cos (6159/1024) ∧ Real.cos (6159/1024) ≤ (385664051/400000000)) ∧ ((-2653210293/10000000000) ≤ Real.sin (6159/1024) ∧ Real.sin (6159/1024) ≤ (-663302573/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 37 64 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 36 64 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((2029548313/2500000000) ≤ Real.cos (1277/2048) ∧ Real.cos (1277/2048) ≤ (8118193253/10000000000)) ∧ ((5839087113/10000000000) ≤ Real.sin (1277/2048) ∧ Real.sin (1277/2048) ≤ (2919543557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 37 64 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 36 64 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((109152629/1000000000) ≤ Real.cos (2993/2048) ∧ Real.cos (2993/2048) ≤ (1091526291/10000000000)) ∧ ((4970125007/5000000000) ≤ Real.sin (2993/2048) ∧ Real.sin (2993/2048) ≤ (1988050003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 37 64 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 36 64 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-6293127041/10000000000) ≤ Real.cos (4611/2048) ∧ Real.cos (4611/2048) ≤ (-9833011/15625000)) ∧ ((3885760931/5000000000) ≤ Real.sin (4611/2048) ∧ Real.sin (4611/2048) ≤ (7771521863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 37 64 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 36 64 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-9898542121/10000000000) ≤ Real.cos (3071/1024) ∧ Real.cos (3071/1024) ≤ (-247463553/250000000)) ∧ ((1420867301/10000000000) ≤ Real.sin (3071/1024) ∧ Real.sin (3071/1024) ≤ (710433651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 37 64 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((19:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (200125/1048576) :=
  rpow_hi 19 (by norm_num) (9/16) 36 64 (200125/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((-1687660113/2000000000) ≤ Real.cos (3797/1024) ∧ Real.cos (3797/1024) ≤ (-2109575141/2500000000)) ∧ ((-2683052533/5000000000) ≤ Real.sin (3797/1024) ∧ Real.sin (3797/1024) ≤ (-1073221013/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (37/64) 37 64 (742167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((20:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3110935/16777216) :=
  rpow_hi 20 (by norm_num) (9/16) 36 64 (3110935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((-64820859/200000000) ≤ Real.cos (8975/2048) ∧ Real.cos (8975/2048) ≤ (-3241042949/10000000000)) ∧ ((-236505339/250000000) ≤ Real.sin (8975/2048) ∧ Real.sin (8975/2048) ≤ (-9460213559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (37/64) 37 64 (2886101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((21:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1513359/8388608) :=
  rpow_hi 21 (by norm_num) (9/16) 36 64 (1513359/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((384894781/1250000000) ≤ Real.cos (2573/512) ∧ Real.cos (2573/512) ≤ (3079158249/10000000000)) ∧ ((-1902827207/2000000000) ≤ Real.sin (2573/512) ∧ Real.sin (2573/512) ≤ (-4757068017/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (37/64) 37 64 (2809515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((22:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2948543/16777216) :=
  rpow_hi 22 (by norm_num) (9/16) 36 64 (2948543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((7999785429/10000000000) ≤ Real.cos (5775/1024) ∧ Real.cos (5775/1024) ≤ (799978543/1000000000)) ∧ ((-1500071521/2500000000) ≤ Real.sin (5775/1024) ∧ Real.sin (5775/1024) ≤ (-6000286083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (37/64) 37 64 (1369117/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((23:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (718933/4194304) :=
  rpow_hi 23 (by norm_num) (9/16) 36 64 (718933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((9984791851/10000000000) ≤ Real.cos (12755/2048) ∧ Real.cos (12755/2048) ≤ (2496197963/2500000000)) ∧ ((-55129999/1000000000) ≤ Real.sin (12755/2048) ∧ Real.sin (12755/2048) ≤ (-551299989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (37/64) 37 64 (2671683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((24:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2807705/16777216) :=
  rpow_hi 24 (by norm_num) (9/16) 36 64 (2807705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((-2466026187/2500000000) ≤ Real.cos (1693/512) ∧ Real.cos (1693/512) ≤ (-9864104747/10000000000)) ∧ ((-1642996507/10000000000) ≤ Real.sin (1693/512) ∧ Real.sin (1693/512) ≤ (-821498253/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((-8735771031/10000000000) ≤ Real.cos (5393/2048) ∧ Real.cos (5393/2048) ≤ (-873577103/1000000000)) ∧ ((4866857763/10000000000) ≤ Real.sin (5393/2048) ∧ Real.sin (5393/2048) ≤ (1216714441/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((9460170247/10000000000) ≤ Real.cos (169/512) ∧ Real.cos (169/512) ≤ (1182521281/1250000000)) ∧ ((3241169369/10000000000) ≤ Real.sin (169/512) ∧ Real.sin (169/512) ≤ (324116937/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((235416977/250000000) ≤ Real.cos (12165/2048) ∧ Real.cos (12165/2048) ≤ (9416679081/10000000000)) ∧ ((-3365435349/10000000000) ≤ Real.sin (12165/2048) ∧ Real.sin (12165/2048) ≤ (-841358837/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-1085069647/5000000000) ≤ Real.cos (3665/2048) ∧ Real.cos (3665/2048) ≤ (-2170139293/10000000000)) ∧ ((9761685071/10000000000) ≤ Real.sin (3665/2048) ∧ Real.sin (3665/2048) ≤ (610105317/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-8799088031/10000000000) ≤ Real.cos (931/256) ∧ Real.cos (931/256) ≤ (-879908803/1000000000)) ∧ ((-1187856521/2500000000) ≤ Real.sin (931/256) ∧ Real.sin (931/256) ≤ (-4751426083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((328661659/625000000) ≤ Real.cos (10785/2048) ∧ Real.cos (10785/2048) ≤ (1051717309/2000000000)) ∧ ((-8505719697/10000000000) ≤ Real.sin (10785/2048) ∧ Real.sin (10785/2048) ≤ (-531607481/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((9043602829/10000000000) ≤ Real.cos (903/2048) ∧ Real.cos (903/2048) ≤ (904360283/1000000000)) ∧ ((266731137/625000000) ≤ Real.sin (903/2048) ∧ Real.sin (903/2048) ≤ (4267698193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 73 128 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 72 128 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-1873670299/10000000000) ≤ Real.cos (3603/2048) ∧ Real.cos (3603/2048) ≤ (-936835149/5000000000)) ∧ ((1964579951/2000000000) ≤ Real.sin (3603/2048) ∧ Real.sin (3603/2048) ≤ (2455724939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 73 128 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 72 128 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-9841619151/10000000000) ≤ Real.cos (6069/2048) ∧ Real.cos (6069/2048) ≤ (-196832383/200000000)) ∧ ((1772718953/10000000000) ≤ Real.sin (6069/2048) ∧ Real.sin (6069/2048) ≤ (886359477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 73 128 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 72 128 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((-1196937151/2000000000) ≤ Real.cos (8337/2048) ∧ Real.cos (8337/2048) ≤ (-2992342877/5000000000)) ∧ ((-1602292563/2000000000) ≤ Real.sin (8337/2048) ∧ Real.sin (8337/2048) ≤ (-4005731407/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 73 128 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 72 128 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((1872244789/5000000000) ≤ Real.cos (10437/2048) ∧ Real.cos (10437/2048) ≤ (3744489579/10000000000)) ∧ ((-9272475279/10000000000) ≤ Real.sin (10437/2048) ∧ Real.sin (10437/2048) ≤ (-4636237639/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 73 128 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 72 128 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((9730029351/10000000000) ≤ Real.cos (12391/2048) ∧ Real.cos (12391/2048) ≤ (1216253669/1250000000)) ∧ ((-576981847/2500000000) ≤ Real.sin (12391/2048) ∧ Real.sin (12391/2048) ≤ (-2307927387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 73 128 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 72 128 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((7898964223/10000000000) ≤ Real.cos (169/256) ∧ Real.cos (169/256) ≤ (30855329/39062500)) ∧ ((6132402807/10000000000) ≤ Real.sin (169/256) ∧ Real.sin (169/256) ≤ (766550351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (73/128) 73 128 (3451397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 72 128 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((717112839/10000000000) ≤ Real.cos (1535/1024) ∧ Real.cos (1535/1024) ≤ (17927821/250000000)) ∧ ((2493563579/2500000000) ≤ Real.sin (1535/1024) ∧ Real.sin (1535/1024) ≤ (9974254317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (73/128) 73 128 (416763/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 72 128 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 74 128 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 73 128 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 74 128 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 73 128 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 74 128 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 73 128 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 74 128 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 73 128 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 74 128 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 73 128 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 74 128 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 73 128 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 74 128 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 73 128 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 74 128 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 73 128 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/32) 38 64 (3015793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 37 64 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (19/32) 38 64 (730129/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 37 64 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 75 128 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 74 128 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 75 128 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 74 128 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 75 128 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 74 128 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 75 128 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 74 128 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 75 128 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 74 128 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 75 128 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 74 128 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 75 128 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 74 128 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 75 128 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 74 128 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 75 128 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 74 128 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 75 128 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 74 128 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 75 128 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 74 128 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 75 128 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 74 128 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 75 128 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 74 128 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 75 128 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 74 128 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 76 128 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 75 128 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 76 128 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 75 128 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 76 128 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 75 128 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 76 128 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 75 128 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 76 128 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 75 128 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 76 128 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 75 128 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 76 128 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 75 128 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 76 128 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 75 128 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 76 128 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 75 128 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 76 128 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 75 128 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 76 128 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 75 128 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 76 128 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 75 128 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 76 128 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 75 128 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 76 128 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 75 128 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 39 64 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 38 64 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 39 64 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 38 64 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 39 64 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 38 64 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6639191581/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1639792787/2500000000) := imul_px (-6639191581/10000000000) (-1639792787/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-47511141/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-219786999/2500000000) := imul_px (-47511141/500000000) (-219786999/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3360808419/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (860207213/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-47511141/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-219786999/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-283304603/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1103823493/2500000000) := imul_px (-283304603/625000000) (-1103823493/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (539467273/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (562147849/2000000000) := imul_nn (539467273/2000000000) (562147849/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1172065229/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-6090407/62500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (349422709/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1931591249/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2106980903/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4328993439/10000000000) := imul_nn (2106980903/5000000000) (4328993439/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (115477967/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1259993943/10000000000) := imul_nn (115477967/1000000000) (1259993943/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3041896577/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3354528319/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (580378643/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (398948149/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1932230927/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-375081207/1000000000) := imul_px (-1932230927/5000000000) (-375081207/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-87113113/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-768307889/10000000000) := imul_px (-87113113/1000000000) (-768307889/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-822565277/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-396283751/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (406152417/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2423277303/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3142683771/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (653292103/2000000000) := imul_nn (3142683771/10000000000) (653292103/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-733471489/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-337603801/2500000000) := imul_px (-733471489/5000000000) (-337603801/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1160059247/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (717544191/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (563819107/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1072862099/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-124891787/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-40431703/1000000000) := imul_px (-124891787/2500000000) (-40431703/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (194491387/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (643998809/2000000000) := imul_nn (194491387/625000000) (643998809/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (910275673/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1232929867/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3675681299/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (268303509/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-69233433/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2648116681/10000000000) := imul_px (-69233433/250000000) (-2648116681/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1244715523/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1130826309/10000000000) := imul_px (-1244715523/10000000000) (-1130826309/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-474392987/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-182256947/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (151935361/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (632405967/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (4740507/40000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (650184517/5000000000) := imul_nn (4740507/40000000) (650184517/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2525746467/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2404347173/10000000000) := imul_px (-2525746467/10000000000) (-2404347173/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (29542597/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1118112087/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-94780691/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (378841331/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (119024481/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1247853463/5000000000) := imul_nn (119024481/500000000) (1247853463/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (836096363/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (942860903/10000000000) := imul_nn (836096363/10000000000) (942860903/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (654207599/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3613819013/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (92664459/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (340108713/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-54709421/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-187361457/10000000000) := imul_px (-54709421/2000000000) (-187361457/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (598408873/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2492764079/10000000000) := imul_nn (598408873/2500000000) (2492764079/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2343283291/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (856614389/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (783737791/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1048326911/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2297658891/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-218906571/1000000000) := imul_px (-2297658891/10000000000) (-218906571/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (117677019/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (687818457/10000000000) := imul_nn (117677019/2000000000) (687818457/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (114061/25000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (618695923/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3723336259/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4881126101/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (905427123183591447/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7250342348739050881/204800000000000000) := imul_nn (905427123183591447/25600000000000000) (7250342348739050881/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (259019/65536) (261237/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (8129/2048) (1109/65536) (by norm_num) hx13
  have hc13r : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265621611/400000000) := cos_encl2 _ (8129/2048) (isub (-3445358019/5000000000) (-265621611/400000000) (imul_py (-6766112533/10000000000) (-338257189/500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-24920701/2000000000) (24920701/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7247853777/10000000000) := sin_encl2 _ (8129/2048) (iadd (-7477900323/10000000000) (-7247853777/10000000000) (imul_py (-3681702093/5000000000) (-3681174957/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-114496137/10000000000) (114496137/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-265621611/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7247853777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-782052933/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-724051211/5000000000) := imul_px (-782052933/5000000000) (-724051211/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1697389313/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-79026963/500000000) := imul_px (-1697389313/10000000000) (-79026963/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-759240733/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-13169411/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1012973473/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3300586841/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (11644840466923187/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9324779192032471073/256000000000000000) := imul_nn (11644840466923187/320000000000000) (9324779192032471073/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5215823/1048576) (5252529/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10223/2048) (18353/1048576) (by norm_num) hx14
  have hc14r : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2925171627/10000000000) := cos_encl2 _ (10223/2048) (isub (2588259759/10000000000) (2925171627/10000000000) (imul_nn (689126137/2500000000) (1378463419/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-168244789/10000000000) (168244789/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9562732017/10000000000) := sin_encl2 _ (10223/2048) (iadd (-9660712189/10000000000) (-9562732017/10000000000) (imul_py (-2403114573/2500000000) (-4805492957/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-48253897/10000000000) (48253897/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2925171627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9562732017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (540124613/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (636130769/10000000000) := imul_nn (540124613/10000000000) (636130769/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-131305891/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-997787589/5000000000) := imul_px (-131305891/625000000) (-997787589/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-978356853/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (425420193/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-7494731/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1305011663/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (955941720988748663/25600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299017402478833753/8000000000000000) := imul_nn (955941720988748663/25600000000000000) (299017402478833753/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3106649/524288) (3125415/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (3043/512) (9383/524288) (by norm_num) hx15
  have hc15r : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9487780663/10000000000) := cos_encl2 _ (3043/512) (isub (9366963481/10000000000) (9487780663/10000000000) (imul_nn (9426617137/10000000000) (9428127007/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-7456707/1250000000) (7456707/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1581982063/5000000000) := sin_encl2 _ (3043/512) (iadd (-14007847/40000000) (-1581982063/5000000000) (imul_py (-3333229839/10000000000) (-3332696037/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-168731911/10000000000) (168731911/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9487780663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1581982063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1876265671/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (495652399/2500000000) := imul_nn (1876265671/10000000000) (495652399/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-36589289/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-126752651/2000000000) := imul_px (-36589289/500000000) (-126752651/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (448954409/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2408029789/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-80673309/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (83906051/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-63492973/625000000) (-364775457/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11134728641/10000000000) (4632367859/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (5628797013/2000000000) (1486957197/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1999171107/1250000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (38639104201/10000000000) := iadd (1999171107/1250000000) (38639104201/10000000000) (iadd (-12150616209/10000000000) (8899960261/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1238132081/1000000000) (33236219749/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-283182923/10000000000) (340340523/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-109767867/100000000) (-380257953/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (2693428639/1250000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (11124047343/2500000000) := isub (2693428639/1250000000) (11124047343/2500000000) (isub (12040980287/10000000000) (2094962667/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-52275839/625000000) (-23819779/312500000) hM hr15 (by norm_num)
  have u2 := imul_px (-157816991/156250000) (-8739001133/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-683543803/625000000) (-9501234061/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6467986151/2500000000) (1710279097/625000000) hT hr15 (by norm_num)
  have v2 := imul_nx (128733161/5000000000) (154361063/5000000000) hM hi15 (by norm_num)
  have hYI := isub (12781611239/5000000000) (2710699923/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-953762427569/5000000000) (-1903731079101/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5386352539/2500000000) (12939605713/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-378187708241/10000000000) (-357190527053/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-473450973/2500000000) (-1365468927/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-380081512133/10000000000) (-17927799799/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (252655709/625000000) (1282709323/2500000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (120651480533/10000000000) (139589956399/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-27109493011/2000000000) (-115520643241/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18632421929/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (4211547687/1000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (905111003/1250000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (15536398391/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18632421929/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (905111003/1250000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (37/64) (19/32) (28267/2048) (3505843/16777216) (18632421929/10000000000) (905111003/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6630797507/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-409376819/625000000) := imul_px (-6630797507/10000000000) (-409376819/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-1012618647/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-187825177/2000000000) := imul_px (-1012618647/10000000000) (-187825177/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3369202493/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (215623181/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1012618647/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-187825177/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt43.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4571401803/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1113461473/2500000000) := imul_px (-4571401803/10000000000) (-1113461473/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1316883011/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2747066747/10000000000) := imul_nn (1316883011/5000000000) (2747066747/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-120219931/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-250968749/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (12969179/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (903970431/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4191007969/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (21534801/50000000) := imul_nn (4191007969/10000000000) (21534801/50000000) hp4 hc4 (by norm_num)
  have hi4 : (38473167/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (668780551/5000000000) := imul_nn (38473167/312500000) (668780551/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2988808659/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (825771301/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2852288719/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (786375491/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-961640161/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-932945549/2500000000) := imul_px (-961640161/2500000000) (-932945549/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-190643409/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-10617789/125000000) := imul_px (-190643409/2000000000) (-10617789/125000000) hp5 hs5 (by norm_num)
  have hS5 : (-171550397/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-13396781/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (949535837/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (574019711/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt46.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt46.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1587748177/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (824465773/2500000000) := imul_nn (1587748177/5000000000) (824465773/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-695094759/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1276202729/10000000000) := imul_px (-695094759/5000000000) (-1276202729/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2317744369/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (28691661/100000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (127220539/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (203975223/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-581453989/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-120724761/2500000000) := imul_px (-581453989/10000000000) (-120724761/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (387306449/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3208474411/10000000000) := imul_nn (387306449/1250000000) (3208474411/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (86814519/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (149141691/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (901833437/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2114175263/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-684067561/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-104571079/400000000) := imul_px (-684067561/2500000000) (-104571079/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-1318857133/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-150484691/1250000000) := imul_px (-1318857133/10000000000) (-150484691/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-124997483/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-228009919/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (457695323/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1512236499/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt49.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt49.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (314081031/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1372478009/10000000000) := imul_nn (314081031/2500000000) (1372478009/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2488605591/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1183318757/5000000000) := imul_px (-2488605591/10000000000) (-1183318757/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (12817213/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (114446809/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-12508061/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (164458871/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt50.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (293973729/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2468406671/10000000000) := imul_nn (293973729/1250000000) (2468406671/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (56773729/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (127166937/1250000000) := imul_nn (56773729/625000000) (127166937/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (652033523/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3612874761/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (11066417/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (83758549/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt51.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-352297663/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-263430739/10000000000) := imul_px (-352297663/10000000000) (-263430739/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (238406677/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (155333619/625000000) := imul_nn (238406677/1000000000) (155333619/625000000) hp11 hs11 (by norm_num)
  have hS11 : (2255836429/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1674722011/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1546158729/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1040127221/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt52.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt52.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt52.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt52.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2316677907/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2209844363/10000000000) := imul_px (-2316677907/10000000000) (-2209844363/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (102958337/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (305893321/5000000000) := imul_nn (102958337/2000000000) (305893321/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-30420739/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1139599659/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3607109143/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2386147763/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt53.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt53.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt53.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt53.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1507974819/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-13921803/100000000) := imul_px (-1507974819/10000000000) (-13921803/100000000) hp13 hc13 (by norm_num)
  have hi13 : (-1747364069/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-815049463/5000000000) := imul_px (-1747364069/10000000000) (-815049463/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1568816297/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-252580641/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (929872537/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15710983/50000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt54.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt54.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt54.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt54.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (38113931/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (707678491/10000000000) := imul_nn (38113931/625000000) (707678491/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-52001669/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1973274049/10000000000) := imul_px (-52001669/250000000) (-1973274049/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-958993401/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (9101957/200000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-110160843/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1168922551/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt55.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt55.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt55.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt55.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1900031917/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2004951647/10000000000) := imul_nn (1900031917/10000000000) (2004951647/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-661669271/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-70691827/1250000000) := imul_px (-661669271/10000000000) (-70691827/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (235259629/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2460049497/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-881990957/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (120677587/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp57 rp58 h1 h2
  have hx16r : (39186382705762673407/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9805953163384710843/256000000000000000) := imul_nn (39186382705762673407/1024000000000000000) (9805953163384710843/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (596039/1048576) (634809/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (601/1024) (19385/1048576) (by norm_num) hx16
  have hc16r : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8428915947/10000000000) := cos_encl2 _ (601/1024) (isub (4111366741/5000000000) (8428915947/10000000000) (imul_nn (8325113277/10000000000) (1040817019/1250000000) pt56.1 hd16.1 (by norm_num)) (imul_px (-20475959/2000000000) (20475959/2000000000) pt56.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5691873949/10000000000) := sin_encl2 _ (601/1024) (iadd (5383062641/10000000000) (5691873949/10000000000) (imul_nn (5536995121/10000000000) (5537941469/10000000000) pt56.2 hd16.1 (by norm_num)) (imul_px (-481039/31250000) (481039/31250000) pt56.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8428915947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5691873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (79257367/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1696837453/10000000000) := imul_nn (79257367/500000000) (1696837453/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1037726377/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1145839507/10000000000) := imul_nn (1037726377/10000000000) (1145839507/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (19735827/78125000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (83137739/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7786771/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (874613721/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp60 rp61 h1 h2
  have hx17r : (20021610399102621673/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40081469178375949317/1024000000000000000) := imul_nn (20021610399102621673/512000000000000000) (40081469178375949317/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1473869/1048576) (1513139/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2917/2048) (19635/1048576) (by norm_num) hx17
  have hc17r : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (822407629/5000000000) := cos_encl2 _ (2917/2048) (isub (1274062071/10000000000) (822407629/5000000000) (imul_nn (729655359/5000000000) (1459566611/10000000000) pt59.1 hd17.1 (by norm_num)) (imul_px (-185248647/10000000000) (185248647/10000000000) pt59.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920240813/10000000000) := sin_encl2 _ (2917/2048) (iadd (493192223/500000000) (9920240813/10000000000) (imul_nn (4945587711/5000000000) (9892909851/10000000000) pt59.2 hd17.1 (by norm_num)) (imul_px (-13665481/5000000000) (13665481/5000000000) pt59.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (822407629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9920240813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (236925183/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (319715833/10000000000) := imul_nn (236925183/10000000000) (319715833/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1834285167/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (6025863/31250000) := imul_nn (1834285167/10000000000) (6025863/31250000) hp17 hs17 (by norm_num)
  have hS17 : (2763111039/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4476602783/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1990020587/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1838751801/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-4721417/25000000) (-1122513859/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (27466753873/10000000000) (50806292439/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (4027728111/10000000000) (5435169161/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1850369699/625000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (55118947741/10000000000) := iadd (1850369699/625000000) (55118947741/10000000000) (iadd (25578187073/10000000000) (2484188929/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2383571159/625000000) (15461547747/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1551446833/10000000000) (-808445863/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (31182847839/10000000000) (102439671/31250000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (6164889687/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (16107394991/5000000000) := isub (6164889687/10000000000) (16107394991/5000000000) (isub (38945584407/10000000000) (63397637821/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-67440059/5000000000) (-19250171/2000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (25317255281/10000000000) (26639963707/10000000000) hT hi17 (by norm_num)
  have hY := iadd (25182375163/10000000000) (6635928213/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3270099681/10000000000) (4417011611/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-162698301/2000000000) (-745178349/10000000000) hM hi17 (by norm_num)
  have hYI := isub (401527803/1000000000) (1307625779/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-477791464329/2500000000) (-119210537821/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (21566009521/10000000000) (5180786133/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-7637874801/1250000000) (-22595182791/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (3955821137/10000000000) (1248748299/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (-57147177271/10000000000) (-20097686193/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (20438123/400000000) (414094839/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-368525556047/10000000000) (-8746644851/250000000) hw hi17 (by norm_num)
  have hZI := isub (70075349423/2000000000) (14774149829/400000000) g3 g4 (by norm_num)
  have hPR2 : (501685173/312500000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (42330724021/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5267171203/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (6403541709/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (501685173/312500000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5267171203/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (37/64) (19/32) (14147/1024) (3261121/16777216) (501685173/312500000) (5267171203/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt62.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt62.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1673562563/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6612257987/10000000000) := imul_px (-1673562563/2500000000) (-6612257987/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-27051623/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1007958977/10000000000) := imul_px (-27051623/250000000) (-1007958977/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (826437437/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3387742013/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-27051623/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1007958977/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp66 rp67 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt65.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt65.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt65.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt65.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4689538699/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4571150623/10000000000) := imul_px (-4689538699/10000000000) (-4571150623/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1306437973/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (340755463/1250000000) := imul_nn (1306437973/5000000000) (340755463/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1383788951/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-118340861/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (765405513/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1718084727/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp69 rp70 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (13303503/31250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4376762901/10000000000) := imul_nn (13303503/31250000) (4376762901/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1337470943/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (289628751/2000000000) := imul_nn (1337470943/10000000000) (289628751/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2873332009/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3193354291/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2868281969/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1583114241/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp72 rp73 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt71.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt71.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-784988363/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1902957201/5000000000) := imul_px (-784988363/2000000000) (-1902957201/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-105985243/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-475718101/5000000000) := imul_px (-105985243/1000000000) (-475718101/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-525804903/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-612560111/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1808429539/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (55369807/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt74.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3297136507/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3422394679/10000000000) := imul_nn (3297136507/10000000000) (3422394679/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1351070087/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-617146609/5000000000) := imul_px (-1351070087/10000000000) (-617146609/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2245526701/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (351229321/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (114339863/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (490249531/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp78 rp79 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt77.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt77.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt77.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt77.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-170918553/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-581374683/10000000000) := imul_px (-170918553/2500000000) (-581374683/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (397267707/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (823248437/2500000000) := imul_nn (397267707/1250000000) (823248437/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1561852489/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (445691977/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (908875277/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (427349281/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp81 rp82 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt80.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt80.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt80.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt80.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2790352281/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2663647309/10000000000) := imul_px (-2790352281/10000000000) (-2663647309/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-718994513/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-131816461/1000000000) := imul_px (-718994513/5000000000) (-131816461/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-76781237/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-13599607/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1098756041/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14776641/50000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp84 rp85 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt83.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (6857651/50000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (746327557/5000000000) := imul_nn (6857651/50000000) (746327557/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2535581413/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-602216147/2500000000) := imul_px (-2535581413/10000000000) (-602216147/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (17878801/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (105746769/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-338069331/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (136615903/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp87 rp88 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (300691651/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1263781733/5000000000) := imul_nn (300691651/1250000000) (1263781733/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (508594829/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (282943677/2500000000) := imul_nn (508594829/5000000000) (282943677/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (79642613/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (896257789/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (679120327/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (20977979/125000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp90 rp91 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt89.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt89.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt89.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt89.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-111859227/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-351895663/10000000000) := imul_px (-111859227/2500000000) (-351895663/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2462606073/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1284981813/5000000000) := imul_nn (2462606073/10000000000) (1284981813/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (525281677/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3233135493/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1963579/6250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2124100973/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp93 rp94 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt92.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt92.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt92.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt92.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1212642297/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-57903391/250000000) := imul_px (-1212642297/5000000000) (-57903391/250000000) hp12 hc12 (by norm_num)
  have hi12 : (91844967/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (111485897/2000000000) := imul_nn (91844967/2000000000) (111485897/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-162078943/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (916999853/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (720190247/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4805631431/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp96 rp97 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt95.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt95.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt95.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt95.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-754737203/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-694605907/5000000000) := imul_px (-754737203/5000000000) (-694605907/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-373756801/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1746401909/10000000000) := imul_px (-373756801/2000000000) (-1746401909/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-458408073/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-472211961/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (173216723/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1529614761/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp99 rp100 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt98.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt98.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt98.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt98.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (141388863/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (405788823/5000000000) := imul_nn (141388863/2000000000) (405788823/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-428693491/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2030486483/10000000000) := imul_px (-428693491/2000000000) (-2030486483/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1126687977/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (67873137/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-16452009/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1028743039/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp102 rp103 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt101.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt101.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt101.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt101.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2004437161/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2112250257/10000000000) := imul_nn (2004437161/10000000000) (2112250257/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-308123087/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-129512067/2500000000) := imul_px (-308123087/5000000000) (-129512067/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (13714831/156250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1225807971/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1027546399/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (510694771/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp105 rp106 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt104.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt104.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt104.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt104.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (32247111/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (108078129/625000000) := imul_nn (32247111/200000000) (108078129/625000000) hp16 hc16 (by norm_num)
  have hi16 : (1145173349/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1258951283/10000000000) := imul_nn (1145173349/10000000000) (1258951283/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1245052367/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2090433003/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (2352539/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (884823027/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp108 rp109 h1 h2
  have hx17r : (10020367294587497393/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80239435117041440631/2048000000000000000) := imul_nn (10020367294587497393/256000000000000000) (80239435117041440631/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (189077/131072) (194027/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (2475/131072) (by norm_num) hx17
  have hc17r : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (639612781/5000000000) := cos_encl2 _ (2993/2048) (isub (451816211/5000000000) (639612781/5000000000) (imul_nn (1091331693/10000000000) (1091526291/10000000000) pt107.1 hd17.1 (by norm_num)) (imul_px (-187699271/10000000000) (187699271/10000000000) pt107.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992172207/2000000000) := sin_encl2 _ (2993/2048) (iadd (4958933427/5000000000) (1992172207/2000000000) (imul_nn (4969238937/5000000000) (1988050003/2000000000) pt107.2 hd17.1 (by norm_num)) (imul_px (-1030551/500000000) (1030551/500000000) pt107.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (639612781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1992172207/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (43911489/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (25990819/1000000000) := imul_nn (43911489/2500000000) (25990819/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (963905879/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1011904949/5000000000) := imul_nn (963905879/5000000000) (1011904949/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (266575069/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1110193549/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (511359677/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (237090997/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp111 rp112 h1 h2
  have hx18r : (5111261157367966741/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4092910927770131813/102400000000000000) := imul_nn (5111261157367966741/128000000000000000) (4092910927770131813/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2340631/1048576) (2381033/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4611/2048) (20201/1048576) (by norm_num) hx18
  have hc18r : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3071119737/5000000000) := cos_encl2 _ (4611/2048) (isub (-6442846769/10000000000) (-3071119737/5000000000) (imul_py (-6293127041/10000000000) (-3145979601/5000000000) pt110.1 hd18.1 (by norm_num)) (imul_px (-9357483/625000000) (9357483/625000000) pt110.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (986595007/1250000000) := sin_encl2 _ (4611/2048) (iadd (191221037/250000000) (986595007/1250000000) (imul_nn (7770079673/10000000000) (7771521863/10000000000) pt110.2 hd18.1 (by norm_num)) (imul_nx (-121238193/10000000000) (121238193/10000000000) pt110.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3071119737/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (986595007/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-126761503/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-577553269/5000000000) := imul_px (-126761503/1000000000) (-577553269/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1438437371/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1552882077/10000000000) := imul_nn (1438437371/10000000000) (1552882077/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (69906783/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1642833829/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3483876079/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5346338029/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp114 rp115 h1 h2
  have hx19r : (41654978238254314353/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10423682041124765357/256000000000000000) := imul_nn (41654978238254314353/1024000000000000000) (10423682041124765357/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3124309/1048576) (3165099/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3071/1024) (20395/1048576) (by norm_num) hx19
  have hc19r : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934516813/5000000000) := cos_encl2 _ (3071/1024) (isub (-9926178257/10000000000) (-4934516813/5000000000) (imul_py (-9898542121/10000000000) (-4948334881/5000000000) pt113.1 hd19.1 (by norm_num)) (imul_px (-3454517/1250000000) (3454517/1250000000) pt113.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (322679161/2000000000) := sin_encl2 _ (3071/1024) (iadd (1228070033/10000000000) (322679161/2000000000) (imul_nn (177574817/1250000000) (710433651/5000000000) pt113.2 hd19.1 (by norm_num)) (imul_nx (-192528503/10000000000) (192528503/10000000000) pt113.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4934516813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (322679161/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-947225773/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1798849841/10000000000) := imul_px (-947225773/5000000000) (-1798849841/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (55960737/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (307923161/10000000000) := imul_nn (55960737/2500000000) (307923161/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-248157943/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1486817817/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3707719027/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (565426119/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp117 rp118 h1 h2
  have hx20r : (42380624473954984203/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (84842133719347954727/2048000000000000000) := imul_nn (42380624473954984203/1024000000000000000) (84842133719347954727/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (3867371/1048576) (3908885/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (3797/1024) (20757/1048576) (by norm_num) hx20
  have hc20r : (-8544524857/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8330422961/10000000000) := cos_encl2 _ (3797/1024) (isub (-8544524857/10000000000) (-8330422961/10000000000) (imul_py (-1687660113/2000000000) (-8436647253/10000000000) pt116.1 hd20.1 (by norm_num)) (imul_nx (-26556073/2500000000) (26556073/2500000000) pt116.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-345821547/625000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5198014001/10000000000) := sin_encl2 _ (3797/1024) (iadd (-345821547/625000000) (-5198014001/10000000000) (imul_py (-2683052533/5000000000) (-5365053687/10000000000) pt116.2 hd20.1 (by norm_num)) (imul_nx (-83519843/5000000000) (83519843/5000000000) pt116.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-8544524857/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8330422961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-345821547/625000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5198014001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1584378567/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-737019183/5000000000) := imul_px (-1584378567/10000000000) (-737019183/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1025989871/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-57485617/625000000) := imul_px (-1025989871/10000000000) (-57485617/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-2080694453/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (12779451/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (670432289/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2367245659/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp120 rp121 h1 h2
  have hx21r : (43070858926459938707/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (538899499742440417/12800000000000000) := imul_nn (43070858926459938707/1024000000000000000) (538899499742440417/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (285883/65536) (288517/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (8975/2048) (1317/65536) (by norm_num) hx21
  have hc21r : (-3431153749/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-610055543/2000000000) := cos_encl2 _ (8975/2048) (isub (-3431153749/10000000000) (-610055543/2000000000) (imul_py (-64820859/200000000) (-1620194257/5000000000) pt119.1 hd21.1 (by norm_num)) (imul_nx (-190110799/10000000000) (190110799/10000000000) pt119.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9525344993/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393171909/10000000000) := sin_encl2 _ (8975/2048) (iadd (-9525344993/10000000000) (-9393171909/10000000000) (imul_py (-236505339/250000000) (-4729151671/5000000000) pt119.2 hd21.1 (by norm_num)) (imul_nx (-65131433/10000000000) (65131433/10000000000) pt119.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-3431153749/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-610055543/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9525344993/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9393171909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-19343821/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-524724099/10000000000) := imul_px (-19343821/312500000) (-524724099/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1718433687/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1615860631/10000000000) := imul_px (-1718433687/10000000000) (-1615860631/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-107987869/400000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-63993081/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (963295469/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (3118630687/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp123 rp124 h1 h2
  have hx22r : (43728977587646755831/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (87541413321586271373/2048000000000000000) := imul_nn (43728977587646755831/1024000000000000000) (87541413321586271373/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1312021/262144) (1322731/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (2573/512) (5355/262144) (by norm_num) hx22
  have hc22r : (2884163841/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3273510203/10000000000) := cos_encl2 _ (2573/512) (isub (2884163841/10000000000) (3273510203/10000000000) (imul_nn (615703159/2000000000) (3079158249/10000000000) pt122.1 hd22.1 (by norm_num)) (imul_nx (-97175977/5000000000) (97175977/5000000000) pt122.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1197129521/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4724625409/5000000000) := sin_encl2 _ (2573/512) (iadd (-1197129521/1250000000) (-4724625409/5000000000) (imul_py (-1902827207/2000000000) (-9512150951/10000000000) pt122.2 hd22.1 (by norm_num)) (imul_px (-62900133/10000000000) (62900133/10000000000) pt122.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2884163841/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3273510203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1197129521/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4724625409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (48298249/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (287654567/5000000000) := imul_nn (48298249/1000000000) (287654567/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1683134017/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-791186449/5000000000) := imul_px (-1683134017/10000000000) (-791186449/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-443342847/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (31682243/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-179959637/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1536257789/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp126 rp127 h1 h2
  have hx23r : (22178918336368165141/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (88800331689354861087/2048000000000000000) := imul_nn (22178918336368165141/512000000000000000) (88800331689354861087/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (5891805/1048576) (5935395/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (5775/1024) (21795/1048576) (by norm_num) hx23
  have hc23r : (3936669709/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8124503367/10000000000) := cos_encl2 _ (5775/1024) (isub (3936669709/5000000000) (8124503367/10000000000) (imul_nn (1599611471/2000000000) (799978543/1000000000) pt125.1 hd23.1 (by norm_num)) (imul_nx (-124717937/10000000000) (124717937/10000000000) pt125.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-3083282139/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5832711737/10000000000) := sin_encl2 _ (5775/1024) (iadd (-3083282139/5000000000) (-5832711737/10000000000) (imul_py (-1500071521/2500000000) (-5998989931/10000000000) pt125.2 hd23.1 (by norm_num)) (imul_px (-83139097/5000000000) (83139097/5000000000) pt125.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (3936669709/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (8124503367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-3083282139/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5832711737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1285019259/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (696298311/5000000000) := imul_nn (1285019259/10000000000) (696298311/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1056992187/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-475982713/5000000000) := imul_px (-1056992187/10000000000) (-475982713/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-7278867/78125000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (363990277/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-355366147/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (584292363/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2807705/16777216) := rpow_mid 24 (by norm_num) rp129 rp130 h1 h2
  have hx24r : (44959927537919023147/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90005662529309582603/2048000000000000000) := imul_nn (44959927537919023147/1024000000000000000) (90005662529309582603/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 6 (6508577/1048576) (6552543/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (12755/2048) (21983/1048576) (by norm_num) hx24
  have hc24r : (9971039819/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996349649/10000000000) := cos_encl2 _ (12755/2048) (isub (9971039819/10000000000) (9996349649/10000000000) (imul_nn (623912351/625000000) (2496197963/2500000000) pt128.1 hd24.1 (by norm_num)) (imul_nx (-11557797/10000000000) (11557797/10000000000) pt128.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (-380313691/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85462861/2500000000) := sin_encl2 _ (12755/2048) (iadd (-380313691/5000000000) (-85462861/2500000000) (imul_py (-55129999/1000000000) (-137794709/2500000000) pt128.2 hd24.1 (by norm_num)) (imul_px (-6541481/312500000) (6541481/312500000) pt128.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9971039819/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9996349649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (-380313691/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-85462861/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (317567081/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (836455849/5000000000) := imul_nn (317567081/2000000000) (836455849/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-127292711/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-13609509/2500000000) := imul_px (-127292711/10000000000) (-13609509/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (656140429/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1564436403/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-952061723/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (529854327/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1368881853/10000000000) (-276809243/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-1053255471/400000000) (915893823/1250000000) hT hI24 (by norm_num)
  have e3 := icmul (952701243/250000000) (2509367547/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (2601945273/2500000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (47200222093/10000000000) := iadd (2601945273/2500000000) (47200222093/10000000000) (iadd (-6925067157/2500000000) (7050341341/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9064861961/10000000000) (43267972041/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (-231811269/10000000000) (104131751/1250000000) hM hI24 (by norm_num)
  have f3 := icmul (-381878133/1250000000) (-40828527/312500000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (9538320817/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (23277404187/5000000000) := isub (9538320817/10000000000) (23277404187/5000000000) (isub (8231807953/10000000000) (4349978331/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-182974717/2500000000) (-669868061/10000000000) hM hr24 (by norm_num)
  have u2 := imul_px (-880140837/5000000000) (-376042429/5000000000) hT hi24 (by norm_num)
  have hY := iadd (-1246090271/5000000000) (-1421952919/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21936628393/10000000000) (11567024463/5000000000) hT hr24 (by norm_num)
  have v2 := imul_nx (11483023/5000000000) (27845281/5000000000) hM hi24 (by norm_num)
  have hYI := isub (21880937831/10000000000) (36111067/15625000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1914834749699/10000000000) (-1911034021377/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17269287109/10000000000) (5401802063/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-320334945251/10000000000) (-30344074793/1000000000) hw hr24 (by norm_num)
  have g2 := imul_px (-68761003/2500000000) (-94010607/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-320609989263/10000000000) (-303534758537/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2742078549/10000000000) (722939029/2000000000) hwi hr24 (by norm_num)
  have g4 := imul_nx (2080658777/2000000000) (24374450641/10000000000) hw hi24 (by norm_num)
  have hZI := isub (-5408093023/2500000000) (-339429937/500000000) g3 g4 (by norm_num)
  have hPR2 : (10005528421/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (47392372231/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2092333027/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (556105749/156250000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10005528421/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 24 σ t (9/16) (37/64) (28321/2048) (2807705/16777216) (10005528421/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp132 rp133 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt131.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt131.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt131.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt131.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-167108857/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6638049989/10000000000) := imul_px (-167108857/250000000) (-6638049989/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-114310037/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1076082039/10000000000) := imul_px (-114310037/1000000000) (-1076082039/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (82891143/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3361950011/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-114310037/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1076082039/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp135 rp136 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt134.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt134.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt134.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt134.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-472829773/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4649320781/10000000000) := imul_px (-472829773/1000000000) (-4649320781/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2566431749/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (132910803/500000000) := imul_nn (2566431749/10000000000) (132910803/500000000) hp3 hs3 (by norm_num)
  have hS3 : (-141265201/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-128737077/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1423331379/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1582134021/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp138 rp139 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt137.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4277113411/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4351143881/10000000000) := imul_nn (4277113411/10000000000) (4351143881/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1430643129/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1525881147/10000000000) := imul_nn (1430643129/10000000000) (1525881147/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2864461401/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3063773111/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (713493627/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (48562737/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp141 rp142 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt140.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt140.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt140.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt140.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3903071631/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3830701973/10000000000) := imul_px (-3903071631/10000000000) (-3830701973/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1143445177/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1046523503/10000000000) := imul_px (-1143445177/10000000000) (-1046523503/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-103861023/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-383464431/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1710529331/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (412298333/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp144 rp145 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt143.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt143.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt143.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt143.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1687283661/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3451746937/10000000000) := imul_nn (1687283661/5000000000) (3451746937/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1269454023/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1170706629/10000000000) := imul_px (-1269454023/10000000000) (-1170706629/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (583989273/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (107392723/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (110268827/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (222696259/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp147 rp148 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt146.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt146.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt146.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt146.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-768964149/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-673273523/10000000000) := imul_px (-768964149/10000000000) (-673273523/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (25063693/78125000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1638272561/5000000000) := imul_nn (25063693/78125000) (1638272561/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1566992943/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (251443069/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (912307003/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2083665079/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp150 rp151 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt149.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt149.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt149.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt149.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2752093169/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2667566397/10000000000) := imul_px (-2752093169/10000000000) (-2667566397/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1512720047/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-88392179/625000000) := imul_px (-1512720047/10000000000) (-88392179/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-592550113/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-131204369/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (427301593/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1376527647/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp153 rp154 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt152.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt152.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt152.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt152.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1466095647/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (782122319/5000000000) := imul_nn (1466095647/10000000000) (782122319/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2493880461/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-150440763/625000000) := imul_px (-2493880461/10000000000) (-150440763/625000000) hp9 hs9 (by norm_num)
  have hS9 : (280995421/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (908222793/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-22335781/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (173001543/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp156 rp157 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt155.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1207265377/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (498877479/2000000000) := imul_nn (1207265377/5000000000) (498877479/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (555257749/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1206539681/10000000000) := imul_nn (555257749/5000000000) (1206539681/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (107821047/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (850652547/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (376571501/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1552542767/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp159 rp160 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt158.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt158.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt158.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt158.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-263527181/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-437227933/10000000000) := imul_px (-263527181/5000000000) (-437227933/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2494241679/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2557281841/10000000000) := imul_nn (2494241679/10000000000) (2557281841/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2168471813/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (593076451/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3247384681/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (128432019/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp162 rp163 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt161.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt161.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt161.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt161.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-609896257/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-475635267/2000000000) := imul_px (-609896257/2500000000) (-475635267/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (390290949/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (478253477/10000000000) := imul_nn (390290949/10000000000) (478253477/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-54222643/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3670037/62500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (363767563/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (917615617/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp165 rp166 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt164.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt164.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt164.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt164.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1446248369/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1354130029/10000000000) := imul_px (-1446248369/10000000000) (-1354130029/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1916954367/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1831423177/10000000000) := imul_px (-1916954367/10000000000) (-1831423177/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-107335099/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-766924109/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1720721263/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (689163727/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp168 rp169 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt167.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt167.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt167.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt167.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (397436367/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (88560813/1000000000) := imul_nn (397436367/5000000000) (88560813/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-105815169/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2043503629/10000000000) := imul_px (-105815169/500000000) (-2043503629/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-18449777/200000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (118684021/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-395582117/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (713151279/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp171 rp172 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt170.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (129216467/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (532550083/2500000000) := imul_nn (129216467/625000000) (532550083/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-54144437/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-454983357/10000000000) := imul_px (-54144437/1000000000) (-454983357/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (572487311/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2248884353/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-937026487/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (129083961/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp174 rp175 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt173.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt173.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt173.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt173.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (800772731/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1684211221/10000000000) := imul_nn (800772731/5000000000) (1684211221/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1231521989/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1319652073/10000000000) := imul_nn (1231521989/10000000000) (1319652073/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (686630021/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1966547787/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (147247751/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (315563999/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp177 rp178 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt176.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt176.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt176.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt176.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (13170373/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (22956707/1250000000) := imul_nn (13170373/1250000000) (22956707/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (989573931/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1014629903/5000000000) := imul_nn (989573931/5000000000) (1014629903/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (712970767/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (411674923/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (568410841/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3607079801/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1801077789/10000000000) (-245083701/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (1572066741/500000000) (24964232959/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (223896341/1250000000) (390264019/1250000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (31431427759/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (10365031913/2000000000) := iadd (31431427759/10000000000) (10365031913/2000000000) (iadd (29640257031/10000000000) (48703047413/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3943758807/1000000000) (56983206627/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1578097413/10000000000) (-244239033/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (16822756827/5000000000) (17248708351/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (2366851/4000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (12457895193/5000000000) := isub (2366851/4000000) (12457895193/5000000000) (isub (20207272101/5000000000) (1464032601/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-3213939/400000000) (-45273157/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (2736887041/1000000000) (14044301021/5000000000) hT hi17 (by norm_num)
  have hY := iadd (5457704387/2000000000) (5608665777/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1457023959/10000000000) (1271048301/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-443900583/5000000000) (-106301887/1250000000) hM hi17 (by norm_num)
  have hYI := isub (461487811/2000000000) (428737221/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-479612131119/2500000000) (-191472244501/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17285766601/10000000000) (2433128357/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-35233008537/10000000000) (-20174087033/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (3421108801/10000000000) (3949959663/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-3976487467/1250000000) (-1622412737/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (91063997/5000000000) (71496467/2000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-19465152403/500000000) (-47368985417/1250000000) hw hi17 (by norm_num)
  have hZI := isub (37913401133/1000000000) (77932106079/2000000000) g3 g4 (by norm_num)
  have hPR2 : (17253822631/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (19050684281/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6060678671/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (25672171499/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17253822631/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6060678671/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (9/16) (73/128) (7087/512) (3408731/16777216) (17253822631/10000000000) (6060678671/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp179 rp180 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt131.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt131.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt131.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt131.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-166206377/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1320440129/2000000000) := imul_px (-166206377/250000000) (-1320440129/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1136926997/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-133783821/1250000000) := imul_px (-1136926997/10000000000) (-133783821/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (83793623/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (679559871/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1136926997/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-133783821/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp181 rp182 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt134.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt134.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt134.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt134.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4687888781/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2304793247/5000000000) := imul_px (-4687888781/10000000000) (-2304793247/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (508899673/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (263549843/1000000000) := imul_nn (508899673/2000000000) (263549843/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1336143861/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1211787139/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (175946421/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (782613931/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp183 rp184 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt137.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2115520111/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4304273599/10000000000) := imul_nn (2115520111/5000000000) (4304273599/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (7076161/50000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1509444439/10000000000) := imul_nn (7076161/50000000) (1509444439/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2894896361/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (154624323/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (176425223/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3074672301/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp185 rp186 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt140.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt140.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt140.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt140.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-481787879/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3782837423/10000000000) := imul_px (-481787879/1250000000) (-3782837423/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-141144739/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1033447211/10000000000) := imul_px (-141144739/1250000000) (-1033447211/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-959406671/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-690350963/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (211705707/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (204122509/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp187 rp188 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt143.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt143.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt143.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt143.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1663829133/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (136150631/400000000) := imul_nn (1663829133/5000000000) (136150631/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-1251807921/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-230886583/2000000000) := imul_px (-1251807921/10000000000) (-230886583/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (473650319/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (678353703/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (88367547/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (35471687/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp189 rp190 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt146.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt146.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt146.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt146.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-37868119/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-331557791/5000000000) := imul_px (-37868119/500000000) (-331557791/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3159750047/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1613555077/5000000000) := imul_nn (3159750047/10000000000) (1613555077/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (322177843/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (205029923/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1800793891/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4113902329/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp191 rp192 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt149.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt149.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt149.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt149.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2707744623/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-262458013/1000000000) := imul_px (-2707744623/10000000000) (-262458013/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1488343353/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-278296931/2000000000) := imul_px (-1488343353/10000000000) (-278296931/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-68553463/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-5742809/100000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2113244429/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1361208837/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp193 rp194 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt152.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt152.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt152.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt152.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (180142963/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1537622303/10000000000) := imul_nn (180142963/1250000000) (1537622303/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1225718191/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2366085831/10000000000) := imul_px (-1225718191/5000000000) (-2366085831/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (43036037/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (963341403/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-338191953/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (356331843/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp195 rp196 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt155.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (296435561/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2449917089/10000000000) := imul_nn (296435561/1250000000) (2449917089/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1090717223/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (592514657/5000000000) := imul_nn (1090717223/10000000000) (592514657/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (169735799/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (853314623/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (75252527/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1541361157/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp197 rp198 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt158.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt158.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt158.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt158.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-4138181/80000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-42911331/1000000000) := imul_px (-4138181/80000000) (-42911331/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2447950423/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1254910297/5000000000) := imul_nn (2447950423/10000000000) (1254910297/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2198500159/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1492072591/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3200475693/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4051181751/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp199 rp200 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt161.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt161.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt161.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt161.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-478536247/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2332453297/10000000000) := imul_px (-478536247/2000000000) (-2332453297/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (382787179/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (469058511/10000000000) := imul_nn (382787179/10000000000) (469058511/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-48545269/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (130338377/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (447907859/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2260120131/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp201 rp202 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt164.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt164.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt164.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt164.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1417555739/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1327265209/10000000000) := imul_px (-1417555739/10000000000) (-1327265209/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-375784647/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-224386157/1250000000) := imul_px (-375784647/2000000000) (-224386157/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-322347363/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-168893331/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1704339637/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1362575503/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp203 rp204 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt167.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt167.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt167.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt167.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (778652183/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (867535849/10000000000) := imul_nn (778652183/10000000000) (867535849/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2073116753/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1000901461/5000000000) := imul_px (-2073116753/10000000000) (-1000901461/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-104135579/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7678501/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-92194279/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (180837021/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp205 rp206 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt170.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2024182307/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2085605777/10000000000) := imul_nn (2024182307/10000000000) (2085605777/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-265054767/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-22272927/500000000) := imul_px (-265054767/5000000000) (-22272927/500000000) hp15 hs15 (by norm_num)
  have hS15 : (47643907/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1138784151/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-17977733/200000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34736193/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp207 rp208 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt173.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt173.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt173.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt173.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (783613897/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (12875953/78125000) := imul_nn (783613897/5000000000) (12875953/78125000) hp16 hc16 (by norm_num)
  have hi16 : (1205133127/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (6456873/50000000) := imul_nn (1205133127/10000000000) (6456873/50000000) hp16 hs16 (by norm_num)
  have hS16 : (2758325469/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1962845143/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (306246477/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (98079009/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-337364009/2000000000) (-1163668557/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (4234964099/10000000000) (868857421/400000000) hT hI16 (by norm_num)
  have e3 := icmul (783613897/312500000) (25751906/9765625) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (13811894379/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (5865964839/1250000000) := iadd (13811894379/5000000000) (5865964839/1250000000) (iadd (1274072027/5000000000) (2569720871/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19071908107/5000000000) (54338607533/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-674293187/10000000000) (-32299433/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (1205133127/625000000) (6456873/3125000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (8805510173/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (139573323/39062500) := isub (8805510173/5000000000) (139573323/39062500) (isub (19136506973/5000000000) (687661259/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-141635483/2000000000) (-26446969/400000000) hM hr16 (by norm_num)
  have u2 := imul_nn (3333063993/2000000000) (17874944903/10000000000) hT hi16 (by norm_num)
  have hY := iadd (319142851/200000000) (8606885339/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10836293543/5000000000) (89113163/39062500) hT hr16 (by norm_num)
  have v2 := imul_py (-138721881/2500000000) (-508415537/10000000000) hM hi16 (by norm_num)
  have hYI := isub (22181002623/10000000000) (5841964313/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-124206543/500000000) (-2406005859/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-479609384537/2500000000) (-957355729341/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9723243713/5000000000) (10813903809/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-79045477039/2500000000) (-300078901553/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (117178031/500000000) (1396480071/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-19614896721/625000000) (-297285941411/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1523853779/5000000000) (3564526521/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-123871075423/5000000000) (-922992883/40000000) hw hi16 (by norm_num)
  have hZI := isub (58448982077/2500000000) (251306677367/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4345582173/2500000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (37400783159/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3572389423/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (12974579161/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4345582173/2500000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3572389423/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (73/128) (37/64) (7087/512) (1725701/8388608) (4345582173/2500000000) (3572389423/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt62.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt62.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6622140011/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-204407213/312500000) := imul_px (-6622140011/10000000000) (-204407213/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-133801119/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-498550627/5000000000) := imul_px (-133801119/1250000000) (-498550627/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3377859989/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (108092787/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-133801119/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-498550627/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt65.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt65.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt65.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt65.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4609725529/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1123338261/2500000000) := imul_px (-4609725529/10000000000) (-1123338261/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (321050843/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (535929611/2000000000) := imul_nn (321050843/1250000000) (535929611/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-61593277/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-51719193/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (46812431/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1682546801/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4165899601/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4282977929/10000000000) := imul_nn (4165899601/10000000000) (4282977929/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (163601461/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1417113031/10000000000) := imul_nn (163601461/1250000000) (1417113031/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2934034061/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3248594069/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (70170237/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (387457479/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt71.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt71.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3827470687/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3711398287/10000000000) := imul_px (-3827470687/10000000000) (-3711398287/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-258383073/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-927808227/10000000000) := imul_px (-258383073/2500000000) (-927808227/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-446718313/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-231402109/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (443319297/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (434370321/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt74.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (320610971/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1663954489/5000000000) := imul_nn (320610971/1000000000) (1663954489/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-656884827/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-37506783/312500000) := imul_px (-656884827/5000000000) (-37506783/312500000) hp6 hs6 (by norm_num)
  have hS6 : (578168271/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (71627619/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (229753767/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (971634549/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt77.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt77.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt77.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt77.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-20725001/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-281982051/5000000000) := imul_px (-20725001/312500000) (-281982051/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3082965011/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3194377557/10000000000) := imul_nn (3082965011/10000000000) (3194377557/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (412368263/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1150570329/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (708494509/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2083006053/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt80.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt80.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt80.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt80.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2701146949/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2578492823/10000000000) := imul_px (-2701146949/10000000000) (-2578492823/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-696008833/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-255204807/2000000000) := imul_px (-696008833/5000000000) (-255204807/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1051673897/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-55470433/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2150454879/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2889988071/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt83.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1325242363/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1442279599/10000000000) := imul_nn (1325242363/10000000000) (1442279599/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2450008249/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-290945963/1250000000) := imul_px (-2450008249/10000000000) (-290945963/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (136784233/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (582463717/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-29955337/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (562420367/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2320525487/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2438243689/10000000000) := imul_nn (2320525487/10000000000) (2438243689/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (981243791/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1091779723/10000000000) := imul_nn (981243791/10000000000) (1091779723/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2594093953/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3603171123/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (681690421/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (165420009/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt89.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt89.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt89.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt89.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-215491423/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-84738783/2500000000) := imul_px (-215491423/5000000000) (-84738783/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2372046757/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (618863921/2500000000) := imul_nn (2372046757/10000000000) (618863921/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2163111107/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3264215991/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1526868589/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2064827887/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt92.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt92.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt92.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt92.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2332923543/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-445586279/2000000000) := imul_px (-2332923543/10000000000) (-445586279/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (441736403/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (536201143/10000000000) := imul_nn (441736403/10000000000) (536201143/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-42453109/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (259071149/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3495473581/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4665856917/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt95.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt95.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt95.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt95.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-29003497/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1334636849/10000000000) := imul_px (-29003497/200000000) (-1334636849/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-897684503/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1677794789/10000000000) := imul_px (-897684503/5000000000) (-1677794789/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-809993643/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-298352253/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (68004183/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (186753883/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt98.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt98.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt98.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt98.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (339192987/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (48674539/625000000) := imul_nn (339192987/5000000000) (48674539/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-102843927/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-974230587/5000000000) := imul_px (-102843927/500000000) (-974230587/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-29425041/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (480440371/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-71354793/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (519800477/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt101.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt101.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt101.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt101.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1921392111/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (25309231/125000000) := imul_nn (1921392111/10000000000) (25309231/125000000) hp15 hc15 (by norm_num)
  have hi15 : (-590714731/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-496585213/10000000000) := imul_px (-590714731/10000000000) (-496585213/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (979790799/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2505178851/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-118436087/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (543015741/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp57 rp58 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt104.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt104.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt104.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt104.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1543996687/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (5174799/31250000) := imul_nn (1543996687/10000000000) (5174799/31250000) hp16 hc16 (by norm_num)
  have hi16 : (1096621559/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (75348499/625000000) := imul_nn (1096621559/10000000000) (75348499/625000000) hp16 hs16 (by norm_num)
  have hS16 : (1261893743/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4161114531/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (149132863/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (69943669/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp60 rp61 h1 h2
  have hx17r : (10020367294587497393/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80239435117041440631/2048000000000000000) := imul_nn (10020367294587497393/256000000000000000) (80239435117041440631/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (189077/131072) (194027/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (2475/131072) (by norm_num) hx17
  have hc17r : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (639612781/5000000000) := cos_encl2 _ (2993/2048) (isub (451816211/5000000000) (639612781/5000000000) (imul_nn (1091331693/10000000000) (1091526291/10000000000) pt107.1 hd17.1 (by norm_num)) (imul_px (-187699271/10000000000) (187699271/10000000000) pt107.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992172207/2000000000) := sin_encl2 _ (2993/2048) (iadd (4958933427/5000000000) (1992172207/2000000000) (imul_nn (4969238937/5000000000) (1988050003/2000000000) pt107.2 hd17.1 (by norm_num)) (imul_px (-1030551/500000000) (1030551/500000000) pt107.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (639612781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1992172207/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (168039911/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (124326627/5000000000) := imul_nn (168039911/10000000000) (124326627/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1844331197/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (484042959/2500000000) := imul_nn (1844331197/10000000000) (484042959/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2691827397/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (881953557/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (99673203/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3684763561/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp209 rp210 h1 h2
  have hx18r : (5111261157367966741/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4092910927770131813/102400000000000000) := imul_nn (5111261157367966741/128000000000000000) (4092910927770131813/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2340631/1048576) (2381033/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4611/2048) (20201/1048576) (by norm_num) hx18
  have hc18r : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3071119737/5000000000) := cos_encl2 _ (4611/2048) (isub (-6442846769/10000000000) (-3071119737/5000000000) (imul_py (-6293127041/10000000000) (-3145979601/5000000000) pt110.1 hd18.1 (by norm_num)) (imul_px (-9357483/625000000) (9357483/625000000) pt110.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (986595007/1250000000) := sin_encl2 _ (4611/2048) (iadd (191221037/250000000) (986595007/1250000000) (imul_nn (7770079673/10000000000) (7771521863/10000000000) pt110.2 hd18.1 (by norm_num)) (imul_nx (-121238193/10000000000) (121238193/10000000000) pt110.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3071119737/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (986595007/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1211640519/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-552049959/5000000000) := imul_px (-1211640519/10000000000) (-552049959/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1374919569/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (371077733/2500000000) := imul_nn (1374919569/10000000000) (371077733/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (740093439/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3305667867/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3368383629/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5169074493/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp211 rp212 h1 h2
  have hx19r : (41654978238254314353/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10423682041124765357/256000000000000000) := imul_nn (41654978238254314353/1024000000000000000) (10423682041124765357/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3124309/1048576) (3165099/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3071/1024) (20395/1048576) (by norm_num) hx19
  have hc19r : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934516813/5000000000) := cos_encl2 _ (3071/1024) (isub (-9926178257/10000000000) (-4934516813/5000000000) (imul_py (-9898542121/10000000000) (-4948334881/5000000000) pt113.1 hd19.1 (by norm_num)) (imul_px (-3454517/1250000000) (3454517/1250000000) pt113.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (322679161/2000000000) := sin_encl2 _ (3071/1024) (iadd (1228070033/10000000000) (322679161/2000000000) (imul_nn (177574817/1250000000) (710433651/5000000000) pt113.2 hd19.1 (by norm_num)) (imul_nx (-192528503/10000000000) (192528503/10000000000) pt113.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4934516813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (322679161/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-904634337/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1717965043/10000000000) := imul_px (-904634337/5000000000) (-1717965043/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (21377791/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (294077581/10000000000) := imul_nn (21377791/1000000000) (294077581/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-82270449/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (198462853/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3582161539/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2731576037/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-669812129/10000000000) (138831383/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (49489100871/10000000000) (75547817329/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-17188052403/5000000000) (-32641335817/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (225674749/156250000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (8609062579/2000000000) := iadd (225674749/156250000) (8609062579/2000000000) (iadd (24409644371/5000000000) (9460831089/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-910148979/2000000000) (21955728359/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1152383641/5000000000) (-465681/3200000) hM hI19 (by norm_num)
  have f3 := icmul (406178029/1000000000) (5587474039/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-8682965809/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (20198715351/10000000000) := isub (-8682965809/10000000000) (20198715351/10000000000) (isub (-309549177/1000000000) (24260495641/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (348961649/5000000000) (381642611/5000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (738358421/2500000000) (4066685143/10000000000) hT hi19 (by norm_num)
  have hY := iadd (1825678491/5000000000) (965994073/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5003935363/2000000000) (-23734425257/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-6203199/500000000) (-3473891/400000000) hM hi19 (by norm_num)
  have hYI := isub (-1246641477/500000000) (-23610361277/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1914810335637/10000000000) (-955504803657/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10793304443/5000000000) (25928649903/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (16415238511/500000000) (86610158923/2500000000) hw hr19 (by norm_num)
  have g2 := imul_nn (461474013/10000000000) (152500693/2000000000) hwi hi19 (by norm_num)
  have hZ := iadd (328766244233/10000000000) (347203139157/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4691189403/10000000000) (-1854251973/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-28155139579/5000000000) (-2553322749/625000000) hw hi19 (by norm_num)
  have hZI := isub (36161974581/10000000000) (13150443803/2500000000) g3 g4 (by norm_num)
  have hPR2 : (3367538991/2500000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (4274245519/1000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (164040999/500000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (16447919831/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3367538991/2500000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (164040999/500000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (37/64) (19/32) (28321/2048) (382253/2097152) (3367538991/2500000000) (164040999/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp213 rp214 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt131.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt131.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt131.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt131.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3306175319/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6566545173/10000000000) := imul_px (-3306175319/5000000000) (-6566545173/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1130786931/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-42579621/400000000) := imul_px (-1130786931/10000000000) (-42579621/400000000) hp2 hs2 (by norm_num)
  have hS2 : (1693824681/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3433454827/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1130786931/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-42579621/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp215 rp216 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt134.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt134.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt134.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt134.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-580978113/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-914038473/2000000000) := imul_px (-580978113/1250000000) (-914038473/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2522752749/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1306487399/5000000000) := imul_nn (2522752749/10000000000) (1306487399/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-630087771/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-568368769/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (695982909/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1548484273/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp217 rp218 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt137.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (837092669/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4257907871/10000000000) := imul_nn (837092669/2000000000) (4257907871/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (699993641/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1493184671/10000000000) := imul_nn (699993641/5000000000) (1493184671/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2925287803/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3121170333/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (27919531/100000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (190104309/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp219 rp220 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt140.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt140.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt140.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt140.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1903071811/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3735570329/10000000000) := imul_px (-1903071811/5000000000) (-3735570329/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-223009823/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1020534141/10000000000) := imul_px (-223009823/2000000000) (-1020534141/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-880855819/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-153599999/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (335380797/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2021134803/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp221 rp222 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt143.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt143.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt143.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt143.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (656280387/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3356450877/10000000000) := imul_nn (656280387/2000000000) (3356450877/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-308601713/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-227677129/2000000000) := imul_px (-308601713/2500000000) (-227677129/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (600136529/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2742050881/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (442497133/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (441374579/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp223 rp224 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt146.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt146.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt146.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt146.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-745935767/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-81638849/1250000000) := imul_px (-745935767/10000000000) (-81638849/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3112077159/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1589210761/5000000000) := imul_nn (3112077159/10000000000) (1589210761/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1654610349/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2088940089/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (888643573/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (101529267/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp225 rp226 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt149.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt149.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt149.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt149.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-53282219/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2582286677/10000000000) := imul_px (-53282219/200000000) (-2582286677/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-366089899/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-684530879/5000000000) := imul_px (-366089899/2500000000) (-684530879/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1009500601/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-123336647/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (261276837/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1346054461/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp227 rp228 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt152.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt152.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt152.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt152.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1416616429/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1511453053/10000000000) := imul_nn (1416616429/10000000000) (1511453053/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-120485733/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-581454169/2500000000) := imul_px (-120485733/500000000) (-581454169/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (101778957/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (203621293/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-79874991/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (183146123/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp229 rp230 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt155.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2329205539/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2406240003/10000000000) := imul_nn (2329205539/10000000000) (2406240003/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1071271859/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1163902629/10000000000) := imul_nn (1071271859/10000000000) (1163902629/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2736321367/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (856086617/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (150354379/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (12241559/80000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp231 rp232 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt158.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt158.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt158.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt158.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-126918111/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-210574693/5000000000) := imul_px (-126918111/2500000000) (-210574693/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (300314857/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (123162013/500000000) := imul_nn (300314857/1250000000) (123162013/500000000) hp11 hs11 (by norm_num)
  have hS11 : (2228648923/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1501598541/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3154290751/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (798687027/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp233 rp234 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt161.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt161.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt161.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt161.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2346679381/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-571902297/2500000000) := imul_px (-2346679381/10000000000) (-571902297/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (375427653/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (460040359/10000000000) := imul_nn (375427653/10000000000) (460040359/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-59015229/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (357793947/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (882429601/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2226737747/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp235 rp236 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt164.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt164.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt164.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt164.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-694716321/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1300933287/10000000000) := imul_px (-694716321/5000000000) (-1300933287/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1841647/10000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-351895213/2000000000) := imul_px (-1841647/10000000) (-351895213/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-15074631/100000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-585345393/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (422017851/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2693999429/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp237 rp238 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt167.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt167.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt167.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt167.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (762762429/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (212458131/2500000000) := imul_nn (762762429/10000000000) (212458131/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2030811803/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-392190529/2000000000) := imul_px (-2030811803/10000000000) (-392190529/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-744700671/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (264487131/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-342740399/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (715866/9765625) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp239 rp240 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt170.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (990903521/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1020972437/5000000000) := imul_nn (990903521/5000000000) (1020972437/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-51901201/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-109033271/2500000000) := imul_px (-51901201/1000000000) (-109033271/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1237106371/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (461286401/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-861752409/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (2969137/100000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-973026003/10000000000) (-128059839/2500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-5964100901/5000000000) (32878553/80000000) hT hI15 (by norm_num)
  have e3 := icmul (2972710563/1000000000) (3062917311/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (673035113/400000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (34226752879/10000000000) := iadd (673035113/400000000) (34226752879/10000000000) (iadd (-2580245561/2000000000) (3597579769/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2138433199/1250000000) (798129083/250000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-31315117/2500000000) (181775899/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-155703603/200000000) (-327099813/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (11642955027/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (19917801969/5000000000) := isub (11642955027/5000000000) (19917801969/5000000000) (isub (8371956897/5000000000) (8012605947/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-430722747/5000000000) (-410295989/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-7184058819/10000000000) (-6031115757/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-8045504313/10000000000) (-1370341547/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27405643181/10000000000) (441627909/156250000) hT hr15 (by norm_num)
  have v2 := imul_nx (36117271/2000000000) (13684887/625000000) hM hi15 (by norm_num)
  have hYI := isub (27186684989/10000000000) (28083599821/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918425331117/10000000000) (-1914699251651/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21607208251/10000000000) (23790588379/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-391731877103/10000000000) (-379456446023/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-123476011/1000000000) (-942361837/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-392966637213/10000000000) (-19019940393/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2141065873/5000000000) (4857906999/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (16701273791/2000000000) (49784289357/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-11910805871/1250000000) (-19662115489/2500000000) g3 g4 (by norm_num)
  have hPR2 : (18068583707/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (18068089163/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8714740993/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (5161065109/2000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18068583707/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8714740993/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (37/64) (75/128) (7087/512) (3505843/16777216) (18068583707/10000000000) (8714740993/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp241 rp242 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt131.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt131.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt131.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt131.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6576640367/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6531081811/10000000000) := imul_px (-6576640367/10000000000) (-6531081811/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1124680069/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-8469933/80000000) := imul_px (-1124680069/10000000000) (-8469933/80000000) hp2 hs2 (by norm_num)
  have hS2 : (3423359633/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3468918189/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1124680069/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-8469933/80000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp243 rp244 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt134.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt134.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt134.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt134.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4608104007/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-906226953/2000000000) := imul_px (-4608104007/10000000000) (-906226953/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1250596449/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1295321993/5000000000) := imul_nn (1250596449/5000000000) (1295321993/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-592372187/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-8298567/78125000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1376512829/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1531902361/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp245 rp246 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt137.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (103509443/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (842408321/2000000000) := imul_nn (103509443/250000000) (842408321/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1384906681/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1477100057/10000000000) := imul_nn (1384906681/10000000000) (1477100057/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1477816673/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3149825029/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (276141951/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1504501209/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp247 rp248 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt140.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt140.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt140.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt140.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-75171707/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1844447201/5000000000) := imul_px (-75171707/200000000) (-1844447201/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-275279107/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-503891287/5000000000) := imul_px (-275279107/2500000000) (-503891287/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-200738001/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-539069373/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (830151541/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (500304961/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp249 rp250 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt143.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt143.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt143.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt143.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3235788829/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3309794351/10000000000) := imul_nn (3235788829/10000000000) (3309794351/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1217247913/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1122561523/10000000000) := imul_px (-1217247913/10000000000) (-1122561523/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (97313473/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1385362489/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (443055169/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (878658321/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp251 rp252 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt146.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt146.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt146.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt146.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-367340717/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-128651417/2000000000) := imul_px (-367340717/5000000000) (-128651417/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (153256209/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (782616743/2500000000) := imul_nn (153256209/500000000) (782616743/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1698155391/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2127467893/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3508179349/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4009125293/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp253 rp254 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt149.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt149.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt149.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt149.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-104847221/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-635168647/2500000000) := imul_px (-104847221/400000000) (-635168647/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1440762389/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-673500051/5000000000) := imul_px (-1440762389/10000000000) (-673500051/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-461512567/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-82641339/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3230339/15625000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2662125191/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp255 rp256 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt152.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt152.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt152.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt152.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (696253239/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (371432297/2500000000) := imul_nn (696253239/5000000000) (371432297/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2368703017/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2286232689/10000000000) := imul_px (-2368703017/10000000000) (-2286232689/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3667823/78125000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1072522493/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-301286057/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (187946251/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp257 rp258 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt155.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (457535999/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (59083537/250000000) := imul_nn (457535999/2000000000) (59083537/250000000) hp10 hc10 (by norm_num)
  have hi10 : (1052173009/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (142894067/1250000000) := imul_nn (1052173009/10000000000) (142894067/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2757161339/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3435863973/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (93860869/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (759522519/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp259 rp260 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt158.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt158.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt158.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt158.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-498250551/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-82666639/2000000000) := imul_px (-498250551/10000000000) (-82666639/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2357930051/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1208762491/5000000000) := imul_nn (2357930051/10000000000) (1208762491/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (564727697/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1511265389/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3108817003/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (196828501/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp261 rp262 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt161.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt161.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt161.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt161.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-287695227/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-448725527/2000000000) := imul_px (-287695227/1250000000) (-448725527/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (73641937/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (451195563/10000000000) := imul_nn (73641937/2000000000) (451195563/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-10662757/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (778903143/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (27164271/78125000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4387765583/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp263 rp264 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt164.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt164.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt164.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt164.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-680933701/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-39847619/312500000) := imul_px (-680933701/5000000000) (-39847619/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-1805110187/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-862284731/5000000000) := imul_px (-1805110187/10000000000) (-862284731/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-140451843/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-99244133/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1671916501/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2663196121/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp265 rp266 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt167.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt167.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt167.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt167.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (186799267/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (416245117/5000000000) := imul_nn (186799267/2500000000) (416245117/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-994684803/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-960468169/5000000000) := imul_px (-994684803/5000000000) (-960468169/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-328660681/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (336269569/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-63490621/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (742259783/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp267 rp268 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt170.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1940319203/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (99959891/500000000) := imul_nn (1940319203/10000000000) (99959891/500000000) hp15 hc15 (by norm_num)
  have hi15 : (-508146763/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-213501461/5000000000) := imul_px (-508146763/10000000000) (-213501461/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1282997841/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2335467389/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-206399967/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (315256861/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-483514733/5000000000) (-32576117/625000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11427785673/10000000000) (2181860717/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (5820957609/2000000000) (299879673/100000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (8354986453/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (16915235431/5000000000) := iadd (8354986453/5000000000) (16915235431/5000000000) (iadd (-12394815139/10000000000) (1921251781/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17742080983/10000000000) (32327065207/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-26107209/2000000000) (170924973/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-1524440289/2000000000) (-640504383/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (23805274867/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (40079802697/10000000000) := isub (23805274867/10000000000) (40079802697/10000000000) (isub (17400231037/10000000000) (8114400313/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-51737053/625000000) (-197063669/2500000000) hM hr15 (by norm_num)
  have u2 := imul_px (-7033664277/10000000000) (-2952429139/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-62891657/80000000) (-3346556477/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (268319239/100000000) (13836245069/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (173469937/10000000000) (5260113/250000000) hM hi15 (by norm_num)
  have hYI := isub (1331075969/500000000) (27499020201/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959205951691/5000000000) (-478671455979/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (23767929077/10000000000) (25953369141/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-383528489511/10000000000) (-74302033437/2000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-329703013/2500000000) (-253724379/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-384847301563/10000000000) (-372525064701/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (115293423/250000000) (5188591901/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (10219705519/1250000000) (97483479881/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-92871742961/10000000000) (-76569052251/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8959244409/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (35691615733/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4769905319/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (3292957423/1250000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8959244409/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4769905319/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (75/128) (19/32) (7087/512) (1716225/8388608) (8959244409/5000000000) (4769905319/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp269 rp270 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6567674313/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3244257913/5000000000) := imul_px (-6567674313/10000000000) (-3244257913/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-469993517/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-869677823/10000000000) := imul_px (-469993517/5000000000) (-869677823/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3432325687/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1755742087/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-469993517/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-869677823/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp271 rp272 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4455727559/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-542518561/1250000000) := imul_px (-4455727559/10000000000) (-542518561/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2651429423/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (345362823/1250000000) := imul_nn (2651429423/10000000000) (345362823/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-63962617/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-414332157/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1711442389/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1893224761/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp273 rp274 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (257729067/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2118116031/5000000000) := imul_nn (257729067/625000000) (2118116031/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (565017531/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (616497439/5000000000) := imul_nn (565017531/5000000000) (616497439/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3875329/12500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (851891937/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2841477451/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3126219639/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp275 rp276 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-753698369/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-731532923/2000000000) := imul_px (-753698369/2000000000) (-731532923/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-849497467/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-374613887/5000000000) := imul_px (-849497467/10000000000) (-374613887/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-133645729/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-250096867/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (124498749/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (475398373/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp277 rp278 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3055920247/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (794070173/2500000000) := imul_nn (3055920247/10000000000) (794070173/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-713221947/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1313132807/10000000000) := imul_px (-713221947/5000000000) (-1313132807/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1193845801/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (117047353/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (56553609/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (531929529/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp279 rp280 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-484606493/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-98052211/2500000000) := imul_px (-484606493/10000000000) (-98052211/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1509335227/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (780891031/2500000000) := imul_nn (1509335227/5000000000) (780891031/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1903085109/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2533974981/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (224012909/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2093711591/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp281 rp282 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-536160821/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-512691819/2000000000) := imul_px (-536160821/2000000000) (-512691819/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1204923091/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1094674947/10000000000) := imul_px (-1204923091/10000000000) (-1094674947/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-194429749/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-14742057/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2379283453/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (618549647/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp283 rp284 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (286282527/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (251296573/2000000000) := imul_nn (286282527/2500000000) (251296573/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1220252511/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1161601633/5000000000) := imul_px (-1220252511/5000000000) (-1161601633/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (45926389/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1226998751/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-61221569/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (769544969/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp285 rp286 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (459273421/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (601878177/2500000000) := imul_nn (459273421/2000000000) (601878177/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (806550119/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (454770867/5000000000) := imul_nn (806550119/10000000000) (454770867/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2663778217/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3634511459/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14906571/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1679086703/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp287 rp288 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-131743879/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-180471421/10000000000) := imul_px (-131743879/5000000000) (-180471421/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (144100741/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2401095849/10000000000) := imul_nn (144100741/625000000) (2401095849/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2400290459/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1727020019/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1525470203/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (510022819/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp289 rp290 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2210158397/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-263212537/1250000000) := imul_px (-2210158397/10000000000) (-263212537/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (282988917/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2067577/31250000) := imul_nn (282988917/5000000000) (2067577/31250000) hp12 hs12 (by norm_num)
  have hS12 : (95066031/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (674169871/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (22605739/62500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (592725899/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp291 rp292 h1 h2
  have hx13r : (905427123183591447/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7250342348739050881/204800000000000000) := imul_nn (905427123183591447/25600000000000000) (7250342348739050881/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (259019/65536) (261237/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (8129/2048) (1109/65536) (by norm_num) hx13
  have hc13r : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265621611/400000000) := cos_encl2 _ (8129/2048) (isub (-3445358019/5000000000) (-265621611/400000000) (imul_py (-6766112533/10000000000) (-338257189/500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-24920701/2000000000) (24920701/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7247853777/10000000000) := sin_encl2 _ (8129/2048) (iadd (-7477900323/10000000000) (-7247853777/10000000000) (imul_py (-3681702093/5000000000) (-3681174957/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-114496137/10000000000) (114496137/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-265621611/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7247853777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-751330149/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1391213867/10000000000) := imul_px (-751330149/5000000000) (-1391213867/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1630707733/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1518447937/10000000000) := imul_px (-1630707733/10000000000) (-1518447937/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-328132059/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-342993/80000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1986210507/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (644671851/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp293 rp294 h1 h2
  have hx14r : (11644840466923187/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9324779192032471073/256000000000000000) := imul_nn (11644840466923187/320000000000000) (9324779192032471073/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5215823/1048576) (5252529/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10223/2048) (18353/1048576) (by norm_num) hx14
  have hc14r : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2925171627/10000000000) := cos_encl2 _ (10223/2048) (isub (2588259759/10000000000) (2925171627/10000000000) (imul_nn (689126137/2500000000) (1378463419/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-168244789/10000000000) (168244789/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9562732017/10000000000) := sin_encl2 _ (10223/2048) (iadd (-9660712189/10000000000) (-9562732017/10000000000) (imul_py (-2403114573/2500000000) (-4805492957/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-48253897/10000000000) (48253897/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2925171627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9562732017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (259152709/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (610433109/10000000000) := imul_nn (259152709/5000000000) (610433109/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2016024809/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-957480369/5000000000) := imul_px (-2016024809/10000000000) (-957480369/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-397111409/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (70944873/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-14907151/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1308398517/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-115285419/5000000000) (16132651/500000000) hM hS14 (by norm_num)
  have e2 := imul_px (-205752167/5000000000) (18058838321/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (1814068963/2500000000) (4273031763/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (165355017/250000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (26927554867/10000000000) := iadd (165355017/250000000) (26927554867/10000000000) (iadd (-160518793/2500000000) (18381491341/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2740514697/2500000000) (783358877/1000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-265768449/5000000000) (12112061/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-14112173663/5000000000) (-6702362583/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (15835279483/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (18294736497/5000000000) := isub (15835279483/10000000000) (18294736497/5000000000) (isub (-10974170849/10000000000) (2091281417/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-247988451/10000000000) (-202463053/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-5565134109/2000000000) (-26405513301/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-7018414749/2500000000) (-13303988177/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3573472901/5000000000) (1685069599/2000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (374015769/5000000000) (819010079/10000000000) hM hi14 (by norm_num)
  have hYI := isub (6327935723/10000000000) (7677316457/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1907495558263/10000000000) (-951850891113/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25854492187/10000000000) (30192413331/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-29109961101/2500000000) (-49334947399/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-760858179/1250000000) (-4951033743/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-30631677459/2500000000) (-103620928541/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (670026169/5000000000) (921522437/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (182275708491/5000000000) (96138959213/2500000000) hw hi14 (by norm_num)
  have hZI := isub (-191607892257/5000000000) (-90677093027/2500000000) g3 g4 (by norm_num)
  have hPR2 : (19188863203/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (10086898281/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9715574917/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (3908315841/1250000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19188863203/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9715574917/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (19/32) (39/64) (28267/2048) (3501117/16777216) (19188863203/10000000000) (9715574917/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp269 rp270 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-327968533/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-323973613/500000000) := imul_px (-327968533/500000000) (-323973613/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-200342147/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-929009631/10000000000) := imul_px (-200342147/2000000000) (-929009631/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (172031467/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (176026387/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-200342147/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-929009631/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp271 rp272 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt43.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4493599993/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4378044279/10000000000) := imul_px (-4493599993/10000000000) (-4378044279/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1294470503/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2700313743/10000000000) := imul_nn (1294470503/5000000000) (2700313743/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1052970653/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-857516539/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1587230271/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (110706507/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp273 rp274 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (410120309/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4214670951/10000000000) := imul_nn (410120309/1000000000) (4214670951/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1204760459/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (654449967/5000000000) := imul_nn (1204760459/10000000000) (654449967/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3048232437/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (839288603/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (279199073/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1540102023/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp275 rp276 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3751035193/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3639107327/10000000000) := imul_px (-3751035193/10000000000) (-3639107327/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-464772431/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-414164297/5000000000) := imul_px (-464772431/5000000000) (-414164297/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-175700689/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-56390583/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (465611467/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (562968863/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp277 rp278 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt46.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt46.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3087826937/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (400852039/1250000000) := imul_nn (3087826937/10000000000) (400852039/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1351809429/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-620484599/5000000000) := imul_px (-1351809429/10000000000) (-620484599/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2385024181/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2924863397/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (510636439/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (505453127/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp279 rp280 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-564041049/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-234218771/5000000000) := imul_px (-564041049/10000000000) (-234218771/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (601132293/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3112389471/10000000000) := imul_nn (601132293/2000000000) (3112389471/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (455245783/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (491285171/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (219768619/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (164931829/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp281 rp282 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2648794153/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2530701211/10000000000) := imul_px (-2648794153/10000000000) (-2530701211/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1276694461/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-582695397/5000000000) := imul_px (-1276694461/10000000000) (-582695397/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-827811021/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-18568839/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2239603443/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2957904931/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp283 rp284 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt49.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt49.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1213924653/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (663079117/5000000000) := imul_nn (1213924653/10000000000) (663079117/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1202308807/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-457353253/2000000000) := imul_px (-1202308807/5000000000) (-457353253/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (12066051/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (625941439/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-165014171/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (335569333/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp285 rp286 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt50.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2268681519/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (5952943/25000000) := imul_nn (2268681519/10000000000) (5952943/25000000) hp10 hc10 (by norm_num)
  have hi10 : (876279049/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (981384517/10000000000) := imul_nn (876279049/10000000000) (981384517/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2654795151/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1816530039/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (355632439/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1652523183/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp287 rp288 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt51.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-84835591/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-253743327/10000000000) := imul_px (-84835591/2500000000) (-253743327/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (459279003/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1196971381/5000000000) := imul_nn (459279003/2000000000) (1196971381/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2315452787/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3379316751/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3007659893/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (809293189/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp289 rp290 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt52.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt52.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt52.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt52.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1114226561/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2125687643/10000000000) := imul_px (-1114226561/5000000000) (-2125687643/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (30949191/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (36780519/625000000) := imul_nn (30949191/625000000) (36780519/625000000) hp12 hs12 (by norm_num)
  have hS12 : (17399933/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (313407277/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3502846949/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4634954249/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp291 rp292 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt53.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt53.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt53.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt53.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1448734347/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1044913/7812500) := imul_px (-1448734347/10000000000) (-1044913/7812500) hp13 hc13 (by norm_num)
  have hi13 : (-1678719241/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-783030329/5000000000) := imul_px (-1678719241/10000000000) (-783030329/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-680867341/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-20964883/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (456031927/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3068893591/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp293 rp294 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt54.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt54.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt54.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt54.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (18287129/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (67909053/1000000000) := imul_nn (18287129/312500000) (67909053/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-998019339/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-946780249/5000000000) := imul_px (-998019339/5000000000) (-946780249/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-388273277/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (297615499/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-17191097/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1175333093/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp295 rp296 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt55.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt55.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt55.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt55.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (910656289/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (9609427/50000000) := imul_nn (910656289/5000000000) (9609427/50000000) hp15 hc15 (by norm_num)
  have hi15 : (-12685119/200000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-271052107/5000000000) := imul_px (-12685119/200000000) (-271052107/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (130595753/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1258558199/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-20154173/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (633228879/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-1022578537/10000000000) (-25506983/625000000) hM hS15 (by norm_num)
  have e2 := imul_px (-1740241/1562500) (4374164527/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (2731968867/1000000000) (28828281/10000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (15159567733/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (18584249163/5000000000) := iadd (15159567733/10000000000) (18584249163/5000000000) (iadd (-12160120937/10000000000) (4170108663/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14420117773/10000000000) (8693761153/2500000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-257249233/10000000000) (10234541/312500000) hM hI15 (by norm_num)
  have f3 := icmul (-38055357/40000000) (-813156321/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (22224175671/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (8909226619/2000000000) := isub (22224175671/10000000000) (8909226619/2000000000) (isub (14092612461/10000000000) (7006458769/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-97595743/1250000000) (-28458009/400000000) hM hr15 (by norm_num)
  have u2 := imul_px (-4381259241/5000000000) (-748225577/1000000000) hT hi15 (by norm_num)
  have hY := iadd (-4771642213/5000000000) (-1638741199/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5027640883/2000000000) (6637918153/2500000000) hT hr15 (by norm_num)
  have v2 := imul_nx (105879729/5000000000) (3220831/125000000) hM hi15 (by norm_num)
  have hYI := isub (4976107587/2000000000) (13169956577/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1911136560441/10000000000) (-1907339308261/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1035168457/400000000) (15110626221/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-91824636323/2500000000) (-2713953963/78125000) hw hr15 (by norm_num)
  have g2 := imul_px (-958400459/5000000000) (-350730739/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-36921534621/1000000000) (-17439451511/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4713413327/10000000000) (363011149/625000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (103397667653/10000000000) (121214973473/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-58250780073/5000000000) (-97589489269/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8602612181/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (8000484741/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2101747051/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (31563700299/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8602612181/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2101747051/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (19/32) (39/64) (14147/1024) (1680297/8388608) (8602612181/5000000000) (2101747051/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H_c31
end EM

#print axioms EM.RB2_H_c31.tile0
#print axioms EM.RB2_H_c31.tile1
#print axioms EM.RB2_H_c31.tile2
#print axioms EM.RB2_H_c31.tile3
#print axioms EM.RB2_H_c31.tile4
#print axioms EM.RB2_H_c31.tile5
#print axioms EM.RB2_H_c31.tile6
#print axioms EM.RB2_H_c31.tile7
#print axioms EM.RB2_H_c31.tile8
#print axioms EM.RB2_H_c31.tile9
