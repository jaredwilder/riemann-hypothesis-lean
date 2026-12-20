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
namespace RB2_H_c32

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

theorem pt0 : ((-4952668733/5000000000) ≤ Real.cos (1679/512) ∧ Real.cos (1679/512) ≤ (-1981067493/2000000000)) ∧ ((-1372694323/10000000000) ≤ Real.sin (1679/512) ∧ Real.sin (1679/512) ≤ (-686347161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2129022723/2500000000) ≤ Real.cos (663/256) ∧ Real.cos (663/256) ≤ (-8516090891/10000000000)) ∧ ((131044353/250000000) ≤ Real.sin (663/256) ∧ Real.sin (663/256) ≤ (5241774121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9623190511/10000000000) ≤ Real.cos (141/512) ∧ Real.cos (141/512) ≤ (601449407/625000000)) ∧ ((543845727/2000000000) ≤ Real.sin (141/512) ∧ Real.sin (141/512) ≤ (679807159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9155010773/10000000000) ≤ Real.cos (3005/512) ∧ Real.cos (3005/512) ≤ (4577505387/5000000000)) ∧ ((-4023155197/10000000000) ≤ Real.sin (3005/512) ∧ Real.sin (3005/512) ≤ (-1005788799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9158827981/10000000000) ≤ Real.cos (455/128) ∧ Real.cos (455/128) ≤ (-457941399/500000000)) ∧ ((-2007228813/5000000000) ≤ Real.sin (455/128) ∧ Real.sin (455/128) ≤ (-32115661/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((4500400959/10000000000) ≤ Real.cos (10607/2048) ∧ Real.cos (10607/2048) ≤ (14063753/31250000)) ∧ ((-4465041747/5000000000) ≤ Real.sin (10607/2048) ∧ Real.sin (10607/2048) ≤ (-8930083493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9174869/9765625) ≤ Real.cos (179/512) ∧ Real.cos (179/512) ≤ (9395065857/10000000000)) ∧ ((856327097/2500000000) ≤ Real.sin (179/512) ∧ Real.sin (179/512) ≤ (3425308389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-468085831/5000000000) ≤ Real.cos (3409/2048) ∧ Real.cos (3409/2048) ≤ (-936171661/10000000000)) ∧ ((4978041347/5000000000) ≤ Real.sin (3409/2048) ∧ Real.sin (3409/2048) ≤ (1991216539/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1923844259/2000000000) ≤ Real.cos (5867/2048) ∧ Real.cos (5867/2048) ≤ (-4809610647/5000000000)) ∧ ((2733236487/10000000000) ≤ Real.sin (5867/2048) ∧ Real.sin (5867/2048) ≤ (341654561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 40 64 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 39 64 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 40 64 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 39 64 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4946088211/5000000000) ≤ Real.cos (6735/2048) ∧ Real.cos (6735/2048) ≤ (-9892176421/10000000000)) ∧ ((-5720817/39062500) ≤ Real.sin (6735/2048) ∧ Real.sin (6735/2048) ≤ (-1464529151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((1196562007/1250000000) ≤ Real.cos (601/2048) ∧ Real.cos (601/2048) ≤ (9572496057/10000000000)) ∧ ((180789493/625000000) ≤ Real.sin (601/2048) ∧ Real.sin (601/2048) ≤ (2892631889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((9246780457/10000000000) ≤ Real.cos (3017/512) ∧ Real.cos (3017/512) ≤ (4623390229/5000000000)) ∧ ((-1903749667/5000000000) ≤ Real.sin (3017/512) ∧ Real.sin (3017/512) ≤ (-3807499333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-831107633/5000000000) ≤ Real.cos (3559/2048) ∧ Real.cos (3559/2048) ≤ (-332443053/2000000000)) ∧ ((4930442181/5000000000) ≤ Real.sin (3559/2048) ∧ Real.sin (3559/2048) ≤ (9860884363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((95201117/200000000) ≤ Real.cos (10667/2048) ∧ Real.cos (10667/2048) ≤ (4760055851/10000000000)) ∧ ((-1099302821/1250000000) ≤ Real.sin (10667/2048) ∧ Real.sin (10667/2048) ≤ (-8794422567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-250327219/2000000000) ≤ Real.cos (1737/1024) ∧ Real.cos (1737/1024) ≤ (-625818047/5000000000)) ∧ ((198427223/200000000) ≤ Real.sin (1737/1024) ∧ Real.sin (1737/1024) ≤ (9921361151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-9704654757/10000000000) ≤ Real.cos (5935/2048) ∧ Real.cos (5935/2048) ≤ (-2426163689/2500000000)) ∧ ((96496019/400000000) ≤ Real.sin (5935/2048) ∧ Real.sin (5935/2048) ≤ (603100119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-6514236241/10000000000) ≤ Real.cos (4099/1024) ∧ Real.cos (4099/1024) ≤ (-81427953/125000000)) ∧ ((-7587142163/10000000000) ≤ Real.sin (4099/1024) ∧ Real.sin (4099/1024) ≤ (-3793571081/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 40 64 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 39 64 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 39 64 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 38 64 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 39 64 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 38 64 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((4820800637/5000000000) ≤ Real.cos (6159/1024) ∧ Real.cos (6159/1024) ≤ (385664051/400000000)) ∧ ((-2653210293/10000000000) ≤ Real.sin (6159/1024) ∧ Real.sin (6159/1024) ≤ (-663302573/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 39 64 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 38 64 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((2029548313/2500000000) ≤ Real.cos (1277/2048) ∧ Real.cos (1277/2048) ≤ (8118193253/10000000000)) ∧ ((5839087113/10000000000) ≤ Real.sin (1277/2048) ∧ Real.sin (1277/2048) ≤ (2919543557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (39/64) 39 64 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 38 64 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((109152629/1000000000) ≤ Real.cos (2993/2048) ∧ Real.cos (2993/2048) ≤ (1091526291/10000000000)) ∧ ((4970125007/5000000000) ≤ Real.sin (2993/2048) ∧ Real.sin (2993/2048) ≤ (1988050003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (39/64) 39 64 (746199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((17:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (97497/524288) :=
  rpow_hi 17 (by norm_num) (19/32) 38 64 (97497/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-2466026187/2500000000) ≤ Real.cos (1693/512) ∧ Real.cos (1693/512) ≤ (-9864104747/10000000000)) ∧ ((-1642996507/10000000000) ≤ Real.sin (1693/512) ∧ Real.sin (1693/512) ≤ (-821498253/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-8735771031/10000000000) ≤ Real.cos (5393/2048) ∧ Real.cos (5393/2048) ≤ (-873577103/1000000000)) ∧ ((4866857763/10000000000) ≤ Real.sin (5393/2048) ∧ Real.sin (5393/2048) ≤ (1216714441/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((9460170247/10000000000) ≤ Real.cos (169/512) ∧ Real.cos (169/512) ≤ (1182521281/1250000000)) ∧ ((3241169369/10000000000) ≤ Real.sin (169/512) ∧ Real.sin (169/512) ≤ (324116937/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((235416977/250000000) ≤ Real.cos (12165/2048) ∧ Real.cos (12165/2048) ≤ (9416679081/10000000000)) ∧ ((-3365435349/10000000000) ≤ Real.sin (12165/2048) ∧ Real.sin (12165/2048) ≤ (-841358837/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-1085069647/5000000000) ≤ Real.cos (3665/2048) ∧ Real.cos (3665/2048) ≤ (-2170139293/10000000000)) ∧ ((9761685071/10000000000) ≤ Real.sin (3665/2048) ∧ Real.sin (3665/2048) ≤ (610105317/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-8799088031/10000000000) ≤ Real.cos (931/256) ∧ Real.cos (931/256) ≤ (-879908803/1000000000)) ∧ ((-1187856521/2500000000) ≤ Real.sin (931/256) ∧ Real.sin (931/256) ≤ (-4751426083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((328661659/625000000) ≤ Real.cos (10785/2048) ∧ Real.cos (10785/2048) ≤ (1051717309/2000000000)) ∧ ((-8505719697/10000000000) ≤ Real.sin (10785/2048) ∧ Real.sin (10785/2048) ≤ (-531607481/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((9043602829/10000000000) ≤ Real.cos (903/2048) ∧ Real.cos (903/2048) ≤ (904360283/1000000000)) ∧ ((266731137/625000000) ≤ Real.sin (903/2048) ∧ Real.sin (903/2048) ≤ (4267698193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-1873670299/10000000000) ≤ Real.cos (3603/2048) ∧ Real.cos (3603/2048) ≤ (-936835149/5000000000)) ∧ ((1964579951/2000000000) ≤ Real.sin (3603/2048) ∧ Real.sin (3603/2048) ≤ (2455724939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-9841619151/10000000000) ≤ Real.cos (6069/2048) ∧ Real.cos (6069/2048) ≤ (-196832383/200000000)) ∧ ((1772718953/10000000000) ≤ Real.sin (6069/2048) ∧ Real.sin (6069/2048) ≤ (886359477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-1196937151/2000000000) ≤ Real.cos (8337/2048) ∧ Real.cos (8337/2048) ≤ (-2992342877/5000000000)) ∧ ((-1602292563/2000000000) ≤ Real.sin (8337/2048) ∧ Real.sin (8337/2048) ≤ (-4005731407/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((1872244789/5000000000) ≤ Real.cos (10437/2048) ∧ Real.cos (10437/2048) ≤ (3744489579/10000000000)) ∧ ((-9272475279/10000000000) ≤ Real.sin (10437/2048) ∧ Real.sin (10437/2048) ≤ (-4636237639/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((9730029351/10000000000) ≤ Real.cos (12391/2048) ∧ Real.cos (12391/2048) ≤ (1216253669/1250000000)) ∧ ((-576981847/2500000000) ≤ Real.sin (12391/2048) ∧ Real.sin (12391/2048) ≤ (-2307927387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((7898964223/10000000000) ≤ Real.cos (169/256) ∧ Real.cos (169/256) ≤ (30855329/39062500)) ∧ ((6132402807/10000000000) ≤ Real.sin (169/256) ∧ Real.sin (169/256) ≤ (766550351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((717112839/10000000000) ≤ Real.cos (1535/1024) ∧ Real.cos (1535/1024) ≤ (17927821/250000000)) ∧ ((2493563579/2500000000) ≤ Real.sin (1535/1024) ∧ Real.sin (1535/1024) ≤ (9974254317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-263379101/400000000) ≤ Real.cos (4689/2048) ∧ Real.cos (4689/2048) ≤ (-1646119381/2500000000)) ∧ ((7526264393/10000000000) ≤ Real.sin (4689/2048) ∧ Real.sin (4689/2048) ≤ (3763132197/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (39/64) 39 64 (2882623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((18:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1507899/8388608) :=
  rpow_hi 18 (by norm_num) (19/32) 38 64 (1507899/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((-62162337/62500000) ≤ Real.cos (6221/2048) ∧ Real.cos (6221/2048) ≤ (-9945973919/10000000000)) ∧ ((1038076483/10000000000) ≤ Real.sin (6221/2048) ∧ Real.sin (6221/2048) ≤ (259519121/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (39/64) 39 64 (697299/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((19:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2920521/16777216) :=
  rpow_hi 19 (by norm_num) (19/32) 38 64 (2920521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 40 64 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 39 64 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 40 64 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 39 64 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-1760761681/2000000000) ≤ Real.cos (2711/1024) ∧ Real.cos (2711/1024) ≤ (-2200952101/2500000000)) ∧ ((296417131/625000000) ≤ Real.sin (2711/1024) ∧ Real.sin (2711/1024) ≤ (4742674097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((2350018329/2500000000) ≤ Real.cos (713/2048) ∧ Real.cos (713/2048) ≤ (9400073317/10000000000)) ∧ ((1705771207/5000000000) ≤ Real.sin (713/2048) ∧ Real.sin (713/2048) ≤ (682308483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((-4781263587/5000000000) ≤ Real.cos (3521/1024) ∧ Real.cos (3521/1024) ≤ (-9562527173/10000000000)) ∧ ((-2925418613/10000000000) ≤ Real.sin (3521/1024) ∧ Real.sin (3521/1024) ≤ (-731354653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((9492963/10000000) ≤ Real.cos (12213/2048) ∧ Real.cos (12213/2048) ≤ (9492963001/10000000000)) ∧ ((-3143827837/10000000000) ≤ Real.sin (12213/2048) ∧ Real.sin (12213/2048) ≤ (-785956959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((222757021/250000000) ≤ Real.cos (965/2048) ∧ Real.cos (965/2048) ≤ (8910280841/10000000000)) ∧ ((4539481837/10000000000) ≤ Real.sin (965/2048) ∧ Real.sin (965/2048) ≤ (2269740919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 73 128 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 72 128 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((-136527269/625000000) ≤ Real.cos (917/512) ∧ Real.cos (917/512) ≤ (-2184436303/10000000000)) ∧ ((1951699137/2000000000) ≤ Real.sin (917/512) ∧ Real.sin (917/512) ≤ (4879247843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 73 128 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 72 128 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 73 128 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 72 128 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 73 128 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 72 128 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 73 128 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 72 128 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 73 128 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 72 128 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (73/128) 73 128 (3451397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 72 128 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((34656573/1000000000) ≤ Real.cos (1573/1024) ∧ Real.cos (1573/1024) ≤ (346565731/10000000000)) ∧ ((1998798561/2000000000) ≤ Real.sin (1573/1024) ∧ Real.sin (1573/1024) ≤ (4996996403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (73/128) 73 128 (416763/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 72 128 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-1373965431/2000000000) ≤ Real.cos (149/64) ∧ Real.cos (149/64) ≤ (-3434913577/5000000000)) ∧ ((3633368783/5000000000) ≤ Real.sin (149/64) ∧ Real.sin (149/64) ≤ (7266737567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (73/128) 73 128 (3227171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 72 128 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 74 128 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 73 128 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 74 128 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 73 128 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 74 128 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 73 128 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 74 128 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 73 128 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 74 128 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 73 128 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 74 128 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 73 128 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 74 128 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 73 128 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 74 128 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 73 128 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 74 128 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((17:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3334109/16777216) :=
  rpow_hi 17 (by norm_num) (73/128) 73 128 (3334109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt208 : ((-9832813567/10000000000) ≤ Real.cos (6809/2048) ∧ Real.cos (6809/2048) ≤ (-4916406783/5000000000)) ∧ ((-1820927611/10000000000) ≤ Real.sin (6809/2048) ∧ Real.sin (6809/2048) ≤ (-182092761/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((-2218083539/2500000000) ≤ Real.cos (1363/512) ∧ Real.cos (1363/512) ≤ (-1774466831/2000000000)) ∧ ((2306603923/5000000000) ≤ Real.sin (1363/512) ∧ Real.sin (1363/512) ≤ (4613207847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((9335158779/10000000000) ≤ Real.cos (751/2048) ∧ Real.cos (751/2048) ≤ (466757939/500000000)) ∧ ((358536059/1000000000) ≤ Real.sin (751/2048) ∧ Real.sin (751/2048) ≤ (3585360591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((9564032519/10000000000) ≤ Real.cos (12261/2048) ∧ Real.cos (12261/2048) ≤ (239100813/250000000)) ∧ ((-2920493447/10000000000) ≤ Real.sin (12261/2048) ∧ Real.sin (12261/2048) ≤ (-1460246723/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-1333772767/5000000000) ≤ Real.cos (1885/1024) ∧ Real.cos (1885/1024) ≤ (-2667545533/10000000000)) ∧ ((9637644983/10000000000) ≤ Real.sin (1885/1024) ∧ Real.sin (1885/1024) ≤ (1204705623/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-8526219381/10000000000) ≤ Real.cos (945/256) ∧ Real.cos (945/256) ≤ (-426310969/500000000)) ∧ ((-5225283063/10000000000) ≤ Real.sin (945/256) ∧ Real.sin (945/256) ≤ (-2612641531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((5743662673/10000000000) ≤ Real.cos (1363/256) ∧ Real.cos (1363/256) ≤ (2871831337/5000000000)) ∧ ((-8185984309/10000000000) ≤ Real.sin (1363/256) ∧ Real.sin (1363/256) ≤ (-2046496077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-993646617/1000000000) ≤ Real.cos (6203/2048) ∧ Real.cos (6203/2048) ≤ (-9936466169/10000000000)) ∧ ((22509021/200000000) ≤ Real.sin (6203/2048) ∧ Real.sin (6203/2048) ≤ (1125451051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-5431677857/10000000000) ≤ Real.cos (8475/2048) ∧ Real.cos (8475/2048) ≤ (-169739933/312500000)) ∧ ((-8396241759/10000000000) ≤ Real.sin (8475/2048) ∧ Real.sin (8475/2048) ≤ (-4198120879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((547236647/1250000000) ≤ Real.cos (10579/2048) ∧ Real.cos (10579/2048) ≤ (4377893177/10000000000)) ∧ ((-280961747/312500000) ≤ Real.sin (10579/2048) ∧ Real.sin (10579/2048) ≤ (-8990775903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((9870490307/10000000000) ≤ Real.cos (6269/1024) ∧ Real.cos (6269/1024) ≤ (2467622577/2500000000)) ∧ ((-802094303/5000000000) ≤ Real.sin (6269/1024) ∧ Real.sin (6269/1024) ≤ (-320837721/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((7429037887/10000000000) ≤ Real.cos (751/1024) ∧ Real.cos (751/1024) ≤ (116078717/156250000)) ∧ ((3346991039/5000000000) ≤ Real.sin (751/1024) ∧ Real.sin (751/1024) ≤ (6693982079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-14670689/5000000000) ≤ Real.cos (3223/2048) ∧ Real.cos (3223/2048) ≤ (-29341377/10000000000)) ∧ ((4999978477/5000000000) ≤ Real.sin (3223/2048) ∧ Real.sin (3223/2048) ≤ (1999991391/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-1785384723/2500000000) ≤ Real.cos (2423/1024) ∧ Real.cos (2423/1024) ≤ (-7141538891/10000000000)) ∧ ((6999887303/10000000000) ≤ Real.sin (2423/1024) ∧ Real.sin (2423/1024) ≤ (874985913/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-9996526407/10000000000) ≤ Real.cos (1595/512) ∧ Real.cos (1595/512) ≤ (-4998263203/5000000000)) ∧ ((52710453/2000000000) ≤ Real.sin (1595/512) ∧ Real.sin (1595/512) ≤ (131776133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp226 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (73/128) 73 128 (3129179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((19:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (200125/1048576) :=
  rpow_hi 19 (by norm_num) (9/16) 72 128 (200125/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 74 128 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((18:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (403397/2097152) :=
  rpow_hi 18 (by norm_num) (73/128) 73 128 (403397/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 74 128 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((19:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (97787/524288) :=
  rpow_hi 19 (by norm_num) (73/128) 73 128 (97787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6496927427/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1604655407/2500000000) := imul_px (-6496927427/10000000000) (-1604655407/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-232465377/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-430154833/5000000000) := imul_px (-232465377/2500000000) (-430154833/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3503072573/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (895344593/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-232465377/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-430154833/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-875978793/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-533285233/1250000000) := imul_px (-875978793/2000000000) (-533285233/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (521260749/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2715879773/10000000000) := imul_nn (521260749/2000000000) (2715879773/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-54801337/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-171225873/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1676442237/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1855570107/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4035303627/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4145458183/10000000000) := imul_nn (4035303627/10000000000) (4145458183/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (552910397/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1206574293/10000000000) := imul_nn (552910397/5000000000) (1206574293/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (631696447/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3460554691/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2782263031/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7655361/25000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3674905403/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3566830833/10000000000) := imul_px (-3674905403/10000000000) (-3566830833/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-103550139/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-730621587/10000000000) := imul_px (-103550139/1250000000) (-730621587/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1008639/19531250) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-53138071/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1953861919/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2331522813/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2971552467/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (24129607/78125000) := imul_nn (2971552467/10000000000) (24129607/78125000) hp6 hc6 (by norm_num)
  have hi6 : (-346765631/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-255375973/2000000000) := imul_px (-346765631/2500000000) (-255375973/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2455129299/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1491156777/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (113359879/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (263660737/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-470093871/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-380463213/10000000000) := imul_px (-470093871/10000000000) (-380463213/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2928269157/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1515011017/5000000000) := imul_nn (2928269157/10000000000) (1515011017/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (496258857/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2601850341/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (436883569/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2042332491/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-324387703/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-310188391/1250000000) := imul_px (-324387703/1250000000) (-310188391/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-116640297/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-529839483/5000000000) := imul_px (-116640297/1000000000) (-529839483/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-152516549/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (120343213/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1164332791/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (94530813/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (553241537/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (303519521/2500000000) := imul_nn (553241537/5000000000) (303519521/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2358140921/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1122398701/5000000000) := imul_px (-2358140921/10000000000) (-1122398701/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (248208439/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1334421297/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-29475339/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (390094307/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2215216771/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1161217671/5000000000) := imul_nn (2215216771/10000000000) (1161217671/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (778047789/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (877400091/10000000000) := imul_nn (778047789/10000000000) (877400091/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2711633649/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3656856639/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14971449/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (331517741/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-126899131/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-173834779/10000000000) := imul_px (-126899131/5000000000) (-173834779/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (555206367/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (92511919/400000000) := imul_nn (555206367/2500000000) (92511919/400000000) hp11 hs11 (by norm_num)
  have hS11 : (2457835387/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (174151093/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1484698959/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (99259667/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-531497457/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2025509491/10000000000) := imul_px (-531497457/2500000000) (-2025509491/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (34026491/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (636428257/10000000000) := imul_nn (34026491/625000000) (636428257/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (331845559/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1457512369/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1756910887/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4606814937/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (905427123183591447/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7250342348739050881/204800000000000000) := imul_nn (905427123183591447/25600000000000000) (7250342348739050881/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (259019/65536) (261237/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (8129/2048) (1109/65536) (by norm_num) hx13
  have hc13r : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265621611/400000000) := cos_encl2 _ (8129/2048) (isub (-3445358019/5000000000) (-265621611/400000000) (imul_py (-6766112533/10000000000) (-338257189/500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-24920701/2000000000) (24920701/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7247853777/10000000000) := sin_encl2 _ (8129/2048) (iadd (-7477900323/10000000000) (-7247853777/10000000000) (imul_py (-3681702093/5000000000) (-3681174957/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-114496137/10000000000) (114496137/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-265621611/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7247853777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1443628523/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1336560039/10000000000) := imul_px (-1443628523/10000000000) (-1336560039/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-313329127/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1458795719/10000000000) := imul_px (-313329127/2000000000) (-1458795719/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-277945741/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (12095233/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1947176139/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1574009609/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-11811751/2500000000) (434290221/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (26849733479/10000000000) (8689947191/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (-18767170799/10000000000) (-17375280507/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (2008828919/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (26508745669/10000000000) := iadd (2008828919/2500000000) (26508745669/10000000000) (iadd (1072099459/400000000) (685687909/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1918137759/1250000000) (66776553/400000000) hT hS13 (by norm_num)
  have f2 := imul_py (-38427969/312500000) (-182547763/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (-4073278651/2000000000) (-18964344347/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (4349433327/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2908187761/1250000000) := isub (4349433327/10000000000) (2908187761/1250000000) (isub (-730745551/500000000) (2899108833/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (250605007/5000000000) (35244837/625000000) hM hr13 (by norm_num)
  have u2 := imul_px (-5405807149/2500000000) (-314303521/156250000) hT hi13 (by norm_num)
  have hY := iadd (-10561009291/5000000000) (-1221969247/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19925316143/10000000000) (-2303738739/1250000000) hT hr13 (by norm_num)
  have v2 := imul_nx (273524197/5000000000) (76496369/1250000000) hM hi13 (by norm_num)
  have hYI := isub (-4107457419/2000000000) (-9488479153/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-76298455143/400000000) (-1903667602539/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15081787109/5000000000) (6901123047/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (254436604509/10000000000) (17210410329/625000000) hw hr13 (by norm_num)
  have g2 := imul_px (-108116143/200000000) (-4400249293/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (249030797359/10000000000) (270966315971/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1245332259/2500000000) (-4031542793/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (138853107449/5000000000) (74707901067/2500000000) hw hi13 (by norm_num)
  have hZI := isub (-37976616663/1250000000) (-281737757691/10000000000) g3 g4 (by norm_num)
  have hPR2 : (19407420917/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (9701679631/2500000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2972598419/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (31728134369/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19407420917/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2972598419/2500000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (39/64) (5/8) (28267/2048) (878721/4194304) (19407420917/10000000000) (2972598419/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt36.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6488713221/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6409675479/10000000000) := imul_px (-6488713221/10000000000) (-6409675479/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-495460161/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-57437647/625000000) := imul_px (-495460161/5000000000) (-57437647/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3511286779/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3590324521/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-495460161/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-57437647/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-883424367/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1075883173/2500000000) := imul_px (-883424367/2000000000) (-1075883173/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2544878843/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1327178077/5000000000) := imul_nn (2544878843/10000000000) (1327178077/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-56614691/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-713208171/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1553958521/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (867676901/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2006661479/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2062179541/5000000000) := imul_nn (2006661479/5000000000) (2062179541/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (147368123/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1280852857/10000000000) := imul_nn (147368123/1250000000) (1280852857/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1553743951/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3411150911/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (546580701/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3016206659/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-914470567/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3548734393/10000000000) := imul_px (-914470567/2500000000) (-3548734393/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-181292123/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-50484877/625000000) := imul_px (-181292123/2000000000) (-50484877/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-275197183/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-68791741/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (182644289/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2208448627/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt40.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt40.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1501289139/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3118282287/10000000000) := imul_nn (1501289139/5000000000) (3118282287/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1314488573/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-301677137/2500000000) := imul_px (-1314488573/10000000000) (-301677137/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (306522989/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (596139761/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (511954317/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1001740079/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt41.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-547149583/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-22720453/500000000) := imul_px (-547149583/10000000000) (-22720453/500000000) hp7 hc7 (by norm_num)
  have hi7 : (2915649753/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3019182031/10000000000) := imul_nn (2915649753/10000000000) (3019182031/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1905034329/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (505257949/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (342760407/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (402092211/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt42.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-641028749/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-244979649/1000000000) := imul_px (-641028749/2500000000) (-244979649/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-247175977/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1128134077/10000000000) := imul_px (-247175977/2000000000) (-1128134077/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-659080667/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15298651/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (438344837/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2892788033/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt43.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt43.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt43.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt43.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (117295587/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1281401993/10000000000) := imul_nn (117295587/1000000000) (1281401993/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2323464669/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1104795057/5000000000) := imul_px (-2323464669/10000000000) (-1104795057/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (513875203/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (84868453/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-32935121/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (683197919/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt44.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt44.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt44.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt44.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1094254777/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (459406097/2000000000) := imul_nn (1094254777/5000000000) (459406097/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (422656299/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (946704073/10000000000) := imul_nn (422656299/5000000000) (946704073/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2702384757/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3654925733/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (356786057/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (203737749/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt45.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt45.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt45.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt45.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-10214481/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-24441219/1000000000) := imul_px (-10214481/312500000) (-24441219/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (1105973783/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (72059623/312500000) := imul_nn (1105973783/5000000000) (72059623/312500000) hp11 hs11 (by norm_num)
  have hS11 : (475104273/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3410513543/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (9142249/31250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (491976241/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt46.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt46.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt46.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt46.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1071793921/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1022367833/5000000000) := imul_px (-1071793921/5000000000) (-1022367833/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (59541123/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (283038571/5000000000) := imul_nn (59541123/1250000000) (283038571/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (231933523/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1365777877/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (425231083/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (450188707/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt47.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt47.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt47.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt47.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-278364209/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1284945407/10000000000) := imul_px (-278364209/2000000000) (-1284945407/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-806385509/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-752268987/5000000000) := imul_px (-806385509/5000000000) (-752268987/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-579943761/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (8083247/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (894538823/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (374668637/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp49 rp50 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt48.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt48.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt48.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt48.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (561548449/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (5213261/80000000) := imul_nn (561548449/10000000000) (5213261/80000000) hp14 hc14 (by norm_num)
  have hi14 : (-1915405629/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1817066871/10000000000) := imul_px (-1915405629/10000000000) (-1817066871/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-598339073/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (146498019/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-126327983/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (47211289/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-17883059/625000000) (233726201/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-1745275367/10000000000) (16306106091/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (3930839143/5000000000) (36492827/40000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (233210959/400000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (12831519521/5000000000) := iadd (233210959/400000000) (12831519521/5000000000) (iadd (-2031404311/10000000000) (4134958073/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8266311393/10000000000) (2023933081/2000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-92209549/2000000000) (49346869/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-13407839403/5000000000) (-12719468097/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (4280819483/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (9349097989/2500000000) := isub (4280819483/2500000000) (9349097989/2500000000) (isub (-4157829131/5000000000) (211614263/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1590961/62500000) (-52645167/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-26462151791/10000000000) (-12539802061/5000000000) hT hi14 (by norm_num)
  have hY := iadd (-26716705551/10000000000) (-2529018479/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3875314943/5000000000) (9002930099/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (170350019/2500000000) (187051331/2500000000) hM hi14 (by norm_num)
  have hYI := isub (3501212281/5000000000) (8321530023/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1911102380753/10000000000) (-953652564287/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3019241333/1000000000) (34538574219/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-62269221929/5000000000) (-13388052959/1250000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1653884487/2500000000) (-5486163401/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-65576990903/5000000000) (-112590587073/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1695450287/10000000000) (90029301/400000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (173285048101/5000000000) (366053625769/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-182179087741/5000000000) (-344319363677/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8847343953/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (38351209753/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (674607141/625000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (15922829827/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8847343953/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (674607141/625000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (39/64) (5/8) (14147/1024) (839921/4194304) (8847343953/5000000000) (674607141/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3275403211/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6470570901/10000000000) := imul_px (-3275403211/5000000000) (-6470570901/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-264719631/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-98636049/1000000000) := imul_px (-264719631/2500000000) (-98636049/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1724596789/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3529429099/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-264719631/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-98636049/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp55 rp56 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt54.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2265635739/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-883375809/2000000000) := imul_px (-2265635739/5000000000) (-883375809/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1262347051/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2634042467/10000000000) := imul_nn (1262347051/5000000000) (2634042467/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-10820779/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-443724973/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (732907789/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1647681977/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt57.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt57.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt57.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt57.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (509579093/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (419120257/1000000000) := imul_nn (509579093/1250000000) (419120257/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (320191621/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (138674723/1000000000) := imul_nn (320191621/2500000000) (138674723/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (748638711/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (206484539/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1373291031/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3034429207/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt60.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-933104829/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3619229631/10000000000) := imul_px (-933104829/2500000000) (-3619229631/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-25196639/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-904767089/10000000000) := imul_px (-25196639/250000000) (-904767089/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-92233059/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-315477007/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (869358251/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1064831059/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp64 rp65 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt63.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (779398779/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3236032697/10000000000) := imul_nn (779398779/2500000000) (3236032697/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-25549987/200000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-233416269/2000000000) := imul_px (-25549987/200000000) (-233416269/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (594932661/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (292055569/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3603259/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (962580773/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt66.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt66.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt66.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt66.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-40208689/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-136768731/2500000000) := imul_px (-40208689/625000000) (-136768731/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (598127733/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3098714779/10000000000) := imul_nn (598127733/2000000000) (3098714779/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (86819581/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1186740383/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3451855817/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (63457743/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp70 rp71 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt69.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1307396859/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2496061041/10000000000) := imul_px (-1307396859/5000000000) (-2496061041/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1347516117/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-24704617/200000000) := imul_px (-1347516117/10000000000) (-24704617/200000000) hp8 hs8 (by norm_num)
  have hS8 : (-439201049/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-4903211/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (21043397/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1413032351/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp73 rp74 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt72.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt72.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt72.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt72.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1280516983/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1393604089/10000000000) := imul_nn (1280516983/10000000000) (1393604089/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1183661447/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-449803003/2000000000) := imul_px (-1183661447/5000000000) (-449803003/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (80422977/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (635511907/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-131491597/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (577049687/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt75.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt75.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt75.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt75.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (559630501/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (9187813/39062500) := imul_nn (559630501/2500000000) (9187813/39062500) hp10 hc10 (by norm_num)
  have hi10 : (23664207/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (526599003/5000000000) := imul_nn (23664207/250000000) (526599003/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2640636889/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1811551971/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (341792543/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1630247693/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp79 rp80 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt78.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt78.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt78.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt78.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-207567/5000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-20405649/625000000) := imul_px (-207567/5000000) (-20405649/625000000) hp11 hc11 (by norm_num)
  have hi11 : (1142408513/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (596105987/2500000000) := imul_nn (1142408513/5000000000) (596105987/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2225502889/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1648306779/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (46381283/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4014671641/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-561020021/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1071542937/5000000000) := imul_px (-561020021/2500000000) (-1071542937/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (424913913/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (257890643/5000000000) := imul_nn (424913913/10000000000) (257890643/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3715439/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (288381921/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (135732641/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4530452927/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp85 rp86 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt84.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt84.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt84.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt84.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-696602519/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-641102889/5000000000) := imul_px (-696602519/5000000000) (-641102889/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-862419157/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-805941397/5000000000) := imul_px (-862419157/5000000000) (-805941397/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1411782233/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-64339047/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1668477711/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2918570133/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp88 rp89 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt87.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt87.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt87.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt87.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (650981491/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (747331879/10000000000) := imul_nn (650981491/10000000000) (747331879/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-493446797/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1869749979/10000000000) := imul_px (-493446797/2500000000) (-1869749979/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-380400371/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (123730757/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-305309477/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (524410077/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp91 rp92 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt90.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt90.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt90.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt90.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (57555869/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (970426227/5000000000) := imul_nn (57555869/312500000) (970426227/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-70780137/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-238005711/5000000000) := imul_px (-70780137/1250000000) (-238005711/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (540493533/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2559506239/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-871550573/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (143202183/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp94 rp95 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt93.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt93.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt93.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt93.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (184817007/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (792864629/5000000000) := imul_nn (184817007/1250000000) (792864629/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (210025647/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (577231693/5000000000) := imul_nn (210025647/2000000000) (577231693/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1279761561/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4145235497/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (89288831/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (863636059/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp97 rp98 h1 h2
  have hx17r : (10020367294587497393/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80239435117041440631/2048000000000000000) := imul_nn (10020367294587497393/256000000000000000) (80239435117041440631/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (189077/131072) (194027/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (2475/131072) (by norm_num) hx17
  have hc17r : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (639612781/5000000000) := cos_encl2 _ (2993/2048) (isub (451816211/5000000000) (639612781/5000000000) (imul_nn (1091331693/10000000000) (1091526291/10000000000) pt96.1 hd17.1 (by norm_num)) (imul_px (-187699271/10000000000) (187699271/10000000000) pt96.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992172207/2000000000) := sin_encl2 _ (2993/2048) (iadd (4958933427/5000000000) (1992172207/2000000000) (imul_nn (4969238937/5000000000) (1988050003/2000000000) pt96.2 hd17.1 (by norm_num)) (imul_px (-1030551/500000000) (1030551/500000000) pt96.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (639612781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1992172207/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (16076317/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (237885771/10000000000) := imul_nn (16076317/1000000000) (237885771/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1764464933/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (370465877/2000000000) := imul_nn (1764464933/10000000000) (370465877/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (680071573/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1095780317/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (388608519/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3579601503/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-222580377/1250000000) (-132826479/1250000000) hM hS17 (by norm_num)
  have e2 := imul_nn (26843968351/10000000000) (24750462443/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (273297389/1000000000) (4044058107/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1111851969/400000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (52482371161/10000000000) := iadd (1111851969/400000000) (52482371161/10000000000) (iadd (5012665067/2000000000) (24219156527/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9395480999/2500000000) (3030624449/500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1454213111/10000000000) (-759001013/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (29995903861/10000000000) (6297919909/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (856415683/1250000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (3207079823/1000000000) := isub (856415683/1250000000) (3207079823/1000000000) (isub (38340925009/10000000000) (62066702091/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-19328219/2000000000) (-62798113/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (24376841217/10000000000) (5123029347/2000000000) hT hi17 (by norm_num)
  have hY := iadd (12140100061/5000000000) (12776174311/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2221012271/10000000000) (3289630333/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-752508813/10000000000) (-344622057/5000000000) hM hi17 (by norm_num)
  have hYI := isub (582051277/2000000000) (2021069573/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957390519381/5000000000) (-1910980310439/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3237991333/1250000000) (30250091553/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-45549916371/10000000000) (-30721525251/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (71416527/156250000) (5603313349/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-40979258643/10000000000) (-12559105951/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2082199/50000000) (179901659/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-177340259197/5000000000) (-168592887271/5000000000) hw hi17 (by norm_num)
  have hZI := isub (168801107171/5000000000) (35540012503/1000000000) g3 g4 (by norm_num)
  have hPR2 : (2963849239/2000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (40219142611/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3242584353/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (16178913757/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2963849239/2000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3242584353/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (19/32) (39/64) (28321/2048) (97497/524288) (2963849239/2000000000) (3242584353/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt99.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt99.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt99.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt99.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2616449/4000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6460729067/10000000000) := imul_px (-2616449/4000000) (-6460729067/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-34956441/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1047336871/10000000000) := imul_px (-34956441/312500000) (-1047336871/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1383551/4000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3539270933/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-34956441/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1047336871/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp55 rp56 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt100.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt100.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt100.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt100.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-456872243/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-890803549/2000000000) := imul_px (-456872243/1000000000) (-890803549/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (38416003/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1284251969/5000000000) := imul_nn (38416003/156250000) (1284251969/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-110984493/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-228686703/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8375113/62500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1521167067/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (810331549/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4166669711/10000000000) := imul_nn (810331549/2000000000) (4166669711/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (677615457/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (365297203/2500000000) := imul_nn (677615457/5000000000) (365297203/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (588362563/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3251922899/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1347624497/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2982355879/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3711621887/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3597284607/10000000000) := imul_px (-3711621887/10000000000) (-3597284607/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-271839499/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-491377679/5000000000) := imul_px (-271839499/2500000000) (-491377679/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-48113067/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-86340427/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (803945499/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1999600521/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp64 rp65 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt103.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt103.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt103.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt103.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3146454851/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (407973327/1250000000) := imul_nn (3146454851/10000000000) (407973327/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1200327581/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1091569733/10000000000) := imul_px (-1200327581/10000000000) (-1091569733/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2376645779/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (729606227/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (407563417/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (227007697/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt104.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt104.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt104.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt104.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-723597053/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-623993299/10000000000) := imul_px (-723597053/10000000000) (-623993299/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1486666059/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3083236583/10000000000) := imul_nn (1486666059/5000000000) (3083236583/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (826524363/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2294431609/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (676179107/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3991267371/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp70 rp71 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt105.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt105.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt105.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt105.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1289470863/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-307431477/1250000000) := imul_px (-1289470863/5000000000) (-307431477/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1417545341/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-325984471/2500000000) := imul_px (-1417545341/10000000000) (-325984471/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-925893/10000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-165020207/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (981675097/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2687329487/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp73 rp74 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt106.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt106.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt106.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt106.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (336377753/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1460443007/10000000000) := imul_nn (336377753/2500000000) (1460443007/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1164194587/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2209075009/10000000000) := imul_px (-1164194587/5000000000) (-2209075009/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (104904503/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3238557/25000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-18251949/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (239127239/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt107.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt107.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt107.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt107.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (68963663/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2321207401/10000000000) := imul_nn (68963663/312500000) (2321207401/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (507495489/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (561386103/5000000000) := imul_nn (507495489/5000000000) (561386103/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (656613807/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3616630201/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (324975999/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (400256671/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp79 rp80 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt108.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt108.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt108.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt108.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-97800687/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-79626653/2000000000) := imul_px (-97800687/2000000000) (-79626653/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (283902431/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2372657731/10000000000) := imul_nn (283902431/1250000000) (2372657731/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2137451793/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (402312117/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1460585723/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (794736883/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt109.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt109.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt109.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt109.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1128656033/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2158184359/10000000000) := imul_px (-1128656033/5000000000) (-2158184359/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (177093643/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (442520893/10000000000) := imul_nn (177093643/5000000000) (442520893/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-119860273/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1060312577/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (818839683/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1104051327/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp85 rp86 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt110.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt110.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt110.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt110.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-667424537/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-12250307/100000000) := imul_px (-667424537/5000000000) (-12250307/100000000) hp13 hc13 (by norm_num)
  have hi13 : (-1769298287/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1656819927/10000000000) := imul_px (-1769298287/10000000000) (-1656819927/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1454709347/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-164718123/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (301212089/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2759385381/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp88 rp89 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (717012851/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (101937749/1250000000) := imul_nn (717012851/10000000000) (101937749/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-243596683/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1843337053/10000000000) := imul_px (-243596683/1250000000) (-1843337053/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-46106031/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (650783869/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-442713019/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (114506041/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp91 rp92 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt112.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt112.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt112.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt112.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (92996537/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1957345977/10000000000) := imul_nn (92996537/500000000) (1957345977/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-497509057/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-409311963/10000000000) := imul_px (-497509057/10000000000) (-409311963/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (280558561/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1304064923/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-235055519/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (101347273/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp94 rp95 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt113.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt113.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt113.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt113.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (287430747/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (772214229/5000000000) := imul_nn (287430747/2000000000) (772214229/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (552555787/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (242025251/2000000000) := imul_nn (552555787/5000000000) (242025251/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2559387979/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (129767447/312500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (82444749/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (85843131/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp97 rp98 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt114.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt114.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt114.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt114.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (11790537/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (168092401/10000000000) := imul_nn (11790537/1250000000) (168092401/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (442949037/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (928658757/5000000000) := imul_nn (442949037/2500000000) (928658757/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (106148491/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (864130141/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (968342823/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1787090067/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1507899/8388608) := rpow_mid 18 (by norm_num) rp116 rp117 h1 h2
  have hx18r : (10232277319418829863/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1024203232410823211/25600000000000000) := imul_nn (10232277319418829863/256000000000000000) (1024203232410823211/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2380547/1048576) (2420989/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4689/2048) (20221/1048576) (by norm_num) hx18
  have hc18r : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3219057423/5000000000) := cos_encl2 _ (4689/2048) (isub (-6729615877/10000000000) (-3219057423/5000000000) (imul_py (-263379101/400000000) (-3291626599/5000000000) pt115.1 hd18.1 (by norm_num)) (imul_px (-9071147/625000000) (9071147/625000000) pt115.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3826620547/5000000000) := sin_encl2 _ (4689/2048) (iadd (29591553/40000000) (3826620547/5000000000) (imul_nn (150497299/200000000) (3763132197/5000000000) pt115.2 hd18.1 (by norm_num)) (imul_nx (-1269767/100000000) (1269767/100000000) pt115.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3219057423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3826620547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-151210741/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1106182213/10000000000) := imul_px (-151210741/1250000000) (-1106182213/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1271088291/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (21495511/156250000) := imul_nn (1271088291/10000000000) (21495511/156250000) hp18 hs18 (by norm_num)
  have hS18 : (1444026347/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (803617123/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3207773937/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2474946419/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2920521/16777216) := rpow_mid 19 (by norm_num) rp119 rp120 h1 h2
  have hx19r : (83389456328946097179/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2608404880669863779/64000000000000000) := imul_nn (83389456328946097179/2048000000000000000) (2608404880669863779/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1582287/524288) (1602865/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6221/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396947469/400000000) := cos_encl2 _ (6221/2048) (isub (-9966345871/10000000000) (-396947469/400000000) (imul_py (-62162337/62500000) (-2486014669/2500000000) pt118.1 hd19.1 (by norm_num)) (imul_px (-20371951/10000000000) (20371951/10000000000) pt118.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233263339/10000000000) := sin_encl2 _ (6221/2048) (iadd (842689731/10000000000) (1233263339/10000000000) (imul_nn (518938293/5000000000) (259519121/2500000000) pt118.2 hd19.1 (by norm_num)) (imul_nx (-39037371/2000000000) (39037371/2000000000) pt118.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-396947469/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1233263339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1734907771/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1649803359/10000000000) := imul_px (-1734907771/10000000000) (-1649803359/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (35024089/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (21468231/1000000000) := imul_nn (35024089/2500000000) (21468231/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-18180089/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1564665133/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3347870293/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1291143787/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-635645211/10000000000) (118170579/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (46296403597/10000000000) (14297400029/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-32963247649/10000000000) (-31346263821/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (12697510737/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (40258906903/10000000000) := iadd (12697510737/10000000000) (40258906903/10000000000) (iadd (22830379193/5000000000) (17901292681/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2013160793/5000000000) (21657776949/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1049054327/5000000000) (-1307761833/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (665457691/2500000000) (407896389/1000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-6797523643/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (21094054839/10000000000) := isub (-6797523643/10000000000) (21094054839/10000000000) (isub (-2718559753/10000000000) (23755885603/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (644454437/10000000000) (352403141/5000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (1937338329/10000000000) (46431077/156250000) hT hi19 (by norm_num)
  have hY := iadd (1290896383/5000000000) (367639521/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6003560241/2500000000) (-22814492641/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-87214689/10000000000) (-54725139/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-958380633/400000000) (-177556859/78125000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959214496613/5000000000) (-47865619719/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (12964324951/5000000000) (6055786133/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (78968860193/2500000000) (166414868423/5000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (45406367/1250000000) (325017539/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (79059672927/2500000000) (83369942981/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5253115211/10000000000) (-427771737/1000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-2574079799/625000000) (-26823195601/10000000000) hw hi19 (by norm_num)
  have hZI := isub (2157008039/1000000000) (18453779707/5000000000) g3 g4 (by norm_num)
  have hPR2 : (12246324937/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (40430641099/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1165180237/2500000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (33235688013/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12246324937/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1165180237/2500000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (19/32) (39/64) (7087/512) (2920521/16777216) (12246324937/10000000000) (1165180237/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1620060309/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1280174001/2000000000) := imul_px (-1620060309/2500000000) (-1280174001/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1047472301/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-975735429/10000000000) := imul_px (-1047472301/10000000000) (-975735429/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (879939691/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (719825999/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1047472301/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-975735429/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt54.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-278384511/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2170853257/5000000000) := imul_px (-278384511/625000000) (-2170853257/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (124086269/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (647303193/2500000000) := imul_nn (124086269/500000000) (647303193/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-233598353/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-742576519/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1434253079/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1613477343/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt57.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt57.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt57.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt57.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3989279103/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2050696791/5000000000) := imul_nn (3989279103/10000000000) (2050696791/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1253322359/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1357032043/10000000000) := imul_nn (1253322359/10000000000) (1357032043/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3054885691/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3358817063/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1343787719/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1485254693/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt60.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3639728697/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3529350337/10000000000) := imul_px (-3639728697/10000000000) (-3529350337/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-982836303/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-882298267/10000000000) := imul_px (-982836303/10000000000) (-882298267/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-292421503/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-85266637/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (340947827/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2088211119/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt63.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3031524619/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3146692063/10000000000) := imul_nn (3031524619/10000000000) (3146692063/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-310557513/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-283715147/2500000000) := imul_px (-310557513/2500000000) (-283715147/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2446681613/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2976158789/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (462509083/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (953350531/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt66.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt66.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt66.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt66.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-624072803/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-530691459/10000000000) := imul_px (-624072803/10000000000) (-530691459/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1450538423/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1502958429/5000000000) := imul_nn (1450538423/5000000000) (1502958429/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (182260881/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (244546733/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3363585929/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3959267389/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt69.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2531201519/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1208131871/5000000000) := imul_px (-2531201519/10000000000) (-1208131871/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1304437447/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1195741397/10000000000) := imul_px (-1304437447/10000000000) (-1195741397/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-708592709/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7300897/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1029574241/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (345440749/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt72.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt72.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt72.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt72.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1237300773/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (84160727/625000000) := imul_nn (1237300773/10000000000) (84160727/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-2287428601/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2173112933/10000000000) := imul_px (-2287428601/10000000000) (-2173112933/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (16522127/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (68788761/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-228280119/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (590413059/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt75.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt75.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt75.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt75.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (269926979/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1134480827/5000000000) := imul_nn (269926979/1250000000) (1134480827/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (228279477/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (253994949/2500000000) := imul_nn (228279477/2500000000) (253994949/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (336015487/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1822368437/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (684837789/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (321278571/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt78.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt78.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt78.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt78.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-199933933/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-314484053/10000000000) := imul_px (-199933933/5000000000) (-314484053/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1100397673/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2296739167/10000000000) := imul_nn (1100397673/5000000000) (2296739167/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (228825603/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3330252821/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (577126627/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1951566011/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2158619689/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-515367831/2500000000) := imul_px (-2158619689/10000000000) (-515367831/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (408732033/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (124034749/2500000000) := imul_nn (408732033/10000000000) (124034749/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (129636341/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1268781497/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (205897823/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2199635509/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt84.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt84.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt84.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt84.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-334618299/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-307958583/2500000000) := imul_px (-334618299/2500000000) (-307958583/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-165707831/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-387139997/2500000000) := imul_px (-165707831/1000000000) (-387139997/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-241767371/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (7389433/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (818643429/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (285071103/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp49 rp50 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt87.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt87.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt87.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt87.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (78085497/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (35857113/500000000) := imul_nn (78085497/1250000000) (35857113/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-947026511/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1794218219/10000000000) := imul_px (-947026511/5000000000) (-1794218219/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-584152879/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (30163577/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-64191541/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1056492811/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp121 rp122 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt90.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt90.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt90.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt90.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1765481317/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (930221009/5000000000) := imul_nn (1765481317/10000000000) (930221009/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-542781459/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-456289953/10000000000) := imul_px (-542781459/10000000000) (-456289953/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (590664219/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2614531443/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-799547623/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (300101429/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-204260269/2000000000) (-110749541/2500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11056634879/10000000000) (4149986607/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (5296443951/2000000000) (2790663027/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (14404283531/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (894090133/250000000) := iadd (14404283531/10000000000) (894090133/250000000) (iadd (-377435507/312500000) (157139501/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16320559973/10000000000) (36155344237/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-117227121/5000000000) (312323291/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-1628344377/2000000000) (-1368869859/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (22852585977/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (11132880091/2500000000) := isub (22852585977/10000000000) (11132880091/2500000000) (isub (8004118341/5000000000) (36389798479/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-181683791/2500000000) (-662055493/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-7505914893/10000000000) (-3151920881/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-8232650057/10000000000) (-1393179451/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24390882999/10000000000) (64318333/25000000) hT hr15 (by norm_num)
  have v2 := imul_nx (42777183/2500000000) (26503001/1250000000) hM hi15 (by norm_num)
  have hYI := isub (24178858991/10000000000) (6389056117/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957373429537/5000000000) (-29858533293/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (30221252441/10000000000) (8642883301/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-178113775523/5000000000) (-337373969163/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-469119681/2500000000) (-275793077/2000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-35810402977/1000000000) (-84688233637/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (666938207/1250000000) (64318333/100000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (43597276009/5000000000) (103928909379/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-98593403723/10000000000) (-40381359359/5000000000) g3 g4 (by norm_num)
  have hPR2 : (635910613/400000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (18998984801/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9526732611/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (31993409099/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (635910613/400000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9526732611/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (39/64) (5/8) (28321/2048) (3221363/16777216) (635910613/400000000) (9526732611/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt99.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt99.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt99.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt99.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-647066163/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6391134187/10000000000) := imul_px (-647066163/1000000000) (-6391134187/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-138319563/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-518027487/5000000000) := imul_px (-138319563/1250000000) (-518027487/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (352933837/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3608865813/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-138319563/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-518027487/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt100.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt100.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt100.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt100.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4490965737/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4378213137/10000000000) := imul_px (-4490965737/10000000000) (-4378213137/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (120838997/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1262394833/5000000000) := imul_nn (120838997/500000000) (1262394833/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-961627367/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-192336831/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (327555859/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (372183673/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1982419633/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1019346603/2500000000) := imul_nn (1982419633/5000000000) (1019346603/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (663095587/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1429878493/10000000000) := imul_nn (663095587/5000000000) (1429878493/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3003211899/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (206752443/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (263641461/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (583722637/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-14477791/40000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3507950291/10000000000) := imul_px (-14477791/40000000) (-3507950291/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-106035463/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-958349789/10000000000) := imul_px (-106035463/1000000000) (-958349789/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-616235851/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-199911203/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (78802999/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (490065849/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt103.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt103.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt103.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt103.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1529793797/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3173679751/10000000000) := imul_nn (1529793797/5000000000) (3173679751/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1167188847/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-10614337/100000000) := imul_px (-1167188847/10000000000) (-10614337/100000000) hp6 hs6 (by norm_num)
  have hS6 : (2443351743/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (743442137/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (408871133/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7022107/78125000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt104.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt104.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt104.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt104.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-701927327/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-60530633/1000000000) := imul_px (-701927327/10000000000) (-60530633/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (576857717/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (186931387/625000000) := imul_nn (576857717/2000000000) (186931387/625000000) hp7 hs7 (by norm_num)
  have hS7 : (54419513/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1184231109/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1646579859/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (243108243/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt105.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt105.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt105.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt105.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1248247839/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-297603111/1250000000) := imul_px (-1248247839/5000000000) (-297603111/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1372227911/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-315562979/2500000000) := imul_px (-1372227911/10000000000) (-315562979/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-377535631/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1236267/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1920931807/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (656869993/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt106.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt106.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt106.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt106.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1300101317/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1411154817/10000000000) := imul_nn (1300101317/10000000000) (1411154817/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2249808847/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2134520863/10000000000) := imul_px (-2249808847/10000000000) (-2134520863/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (109006011/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1398792147/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4110963/125000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (492959109/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt107.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt107.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt107.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt107.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (106442537/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (559794979/2500000000) := imul_nn (106442537/500000000) (559794979/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (489561323/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1083095363/10000000000) := imul_nn (489561323/5000000000) (1083095363/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (534776159/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3637972063/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (325122803/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (197006809/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt108.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt108.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt108.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt108.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-117755207/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-47936543/1250000000) := imul_px (-117755207/2500000000) (-47936543/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (546924451/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (57135141/250000000) := imul_nn (546924451/2500000000) (57135141/250000000) hp11 hs11 (by norm_num)
  have hS11 : (2202859967/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3254479719/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (283794341/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (241341257/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt109.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt109.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt109.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt109.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2171347763/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1037997409/5000000000) := imul_px (-2171347763/10000000000) (-1037997409/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (340698869/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (106417137/2500000000) := imul_nn (340698869/10000000000) (106417137/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (7878051/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1178484901/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3178642279/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (214356433/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt110.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt110.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt110.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt110.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1282409737/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-36778293/312500000) := imul_px (-1282409737/10000000000) (-36778293/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-1699791681/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1591731767/10000000000) := imul_px (-1699791681/10000000000) (-1591731767/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1250897533/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (63181/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (739425299/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2695396893/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp49 rp50 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (344023943/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (97819817/1250000000) := imul_nn (344023943/5000000000) (97819817/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-935024883/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1768872289/10000000000) := imul_px (-935024883/5000000000) (-1768872289/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-562849647/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (784138061/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6112487/156250000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (231631151/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp121 rp122 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt112.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt112.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt112.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt112.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (71314903/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (938126103/5000000000) := imul_nn (71314903/400000000) (938126103/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-238448511/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-49044237/1250000000) := imul_px (-238448511/5000000000) (-49044237/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (76251433/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2660390267/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-86809619/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (133542677/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp123 rp124 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt113.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt113.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt113.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt113.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1376223123/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1478949623/10000000000) := imul_nn (1376223123/10000000000) (1478949623/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1058258463/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (579410383/5000000000) := imul_nn (1058258463/10000000000) (579410383/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2596246051/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (413933989/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (190162273/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (846495737/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-323385929/2000000000) (-973592269/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1314840267/5000000000) (4686808819/2000000000) hT hI16 (by norm_num)
  have e3 := icmul (1376223123/625000000) (1478949623/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (23032320857/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (23061822897/5000000000) := iadd (23032320857/10000000000) (23061822897/5000000000) (iadd (1012750889/10000000000) (11230225913/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17951241311/5000000000) (28647950977/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-132264959/2000000000) (-17827713/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (1058258463/625000000) (579410383/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (8716330609/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (41025091341/10000000000) := isub (8716330609/5000000000) (41025091341/10000000000) (isub (17986896737/5000000000) (57957226749/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-577714697/10000000000) (-516083671/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (3658561759/2500000000) (8020080829/5000000000) hT hi16 (by norm_num)
  have hY := iadd (14056532339/10000000000) (15524077987/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4757814339/2500000000) (2047132027/1000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-226332181/5000000000) (-396846923/10000000000) hM hi16 (by norm_num)
  have hYI := isub (19428104279/10000000000) (2615498079/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959197406769/5000000000) (-1914590609073/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (945315361/312500000) (8651123047/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-2269767429/80000000) (-32936298341/1250000000) hw hr16 (by norm_num)
  have g2 := imul_nn (3201241539/10000000000) (802008083/2000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-140259843543/5000000000) (-259480346313/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2081543773/5000000000) (1279457517/2500000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-55576893683/2500000000) (-202613171523/10000000000) hw hi16 (by norm_num)
  have hZI := isub (206776259069/10000000000) (71070439/3125000) g3 g4 (by norm_num)
  have hPR2 : (6904620913/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (294874371/78125000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1005953573/1250000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (32495546519/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6904620913/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1005953573/1250000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (39/64) (5/8) (7087/512) (3097131/16777216) (6904620913/5000000000) (1005953573/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp126 rp127 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt125.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt125.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt125.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt125.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1668543437/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3313534719/5000000000) := imul_px (-1668543437/2500000000) (-3313534719/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-75361827/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1136895681/10000000000) := imul_px (-75361827/625000000) (-1136895681/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (831456563/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1686465281/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-75361827/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1136895681/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp129 rp130 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt128.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt128.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt128.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt128.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1191141403/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4686083251/10000000000) := imul_px (-1191141403/2500000000) (-4686083251/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2499635099/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (161981891/625000000) := imul_nn (2499635099/10000000000) (161981891/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-8992121/62500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1313152689/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1293845867/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (58192583/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp132 rp133 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt131.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt131.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt131.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt131.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (84976297/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4324634231/10000000000) := imul_nn (84976297/200000000) (4324634231/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1507267333/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1604649001/10000000000) := imul_nn (1507267333/10000000000) (1604649001/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (281007549/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1505740771/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7002783/25000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (382432947/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp135 rp136 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt134.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt134.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt134.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt134.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3879912193/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-380620241/1000000000) := imul_px (-3879912193/10000000000) (-380620241/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-306120203/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-225472921/2000000000) := imul_px (-306120203/2500000000) (-225472921/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1069836703/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-198680217/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (394158097/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1932098971/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp138 rp139 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt137.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt137.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt137.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt137.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1701540053/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (217407551/625000000) := imul_nn (1701540053/5000000000) (217407551/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-1188589951/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-272732471/2500000000) := imul_px (-1188589951/10000000000) (-272732471/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2333243403/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (670949987/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (388042437/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (841169087/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp141 rp142 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-850812329/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-755578821/10000000000) := imul_px (-850812329/10000000000) (-755578821/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (99626533/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3257981361/10000000000) := imul_nn (99626533/312500000) (3257981361/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (741215537/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1928221127/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3576091493/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (256196903/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp144 rp145 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt143.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt143.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt143.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt143.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1355934907/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-16411069/62500000) := imul_px (-1355934907/5000000000) (-16411069/62500000) hp8 hc8 (by norm_num)
  have hi8 : (-793239133/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-297516307/2000000000) := imul_px (-793239133/5000000000) (-297516307/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-61471937/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-697549913/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1989613227/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2611568913/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp147 rp148 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt146.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt146.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt146.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt146.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (153743551/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (408785553/2500000000) := imul_nn (153743551/1000000000) (408785553/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-12245023/50000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2361094899/10000000000) := imul_px (-12245023/50000000) (-2361094899/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (30799677/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (937592299/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-459391373/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (125237007/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp150 rp151 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt149.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt149.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt149.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt149.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (475532681/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2458913001/10000000000) := imul_nn (475532681/2000000000) (2458913001/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (9252769/78125000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (640102419/5000000000) := imul_nn (9252769/78125000) (640102419/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (107426407/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (33965053/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (724963059/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (382669713/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp153 rp154 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt152.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt152.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt152.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt152.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-303563453/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-12923889/250000000) := imul_px (-303563453/5000000000) (-12923889/250000000) hp11 hc11 (by norm_num)
  have hi11 : (619161983/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2541783687/10000000000) := imul_nn (619161983/2500000000) (2541783687/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2078533269/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (143977487/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3201610991/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4072462539/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp156 rp157 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt155.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt155.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt155.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt155.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1225640747/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1196131109/5000000000) := imul_px (-1225640747/5000000000) (-1196131109/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (311940647/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (199281021/5000000000) := imul_nn (311940647/10000000000) (199281021/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-14909929/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (243643761/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1756775819/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4471024581/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp159 rp160 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt158.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt158.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt158.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt158.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-345559399/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-645158789/5000000000) := imul_px (-345559399/2500000000) (-645158789/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-490560837/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-469573849/2500000000) := imul_px (-490560837/2500000000) (-469573849/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1754985821/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-100378757/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (155130829/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (518545837/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp162 rp163 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt161.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt161.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt161.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt161.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (43324687/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (191427223/2000000000) := imul_nn (43324687/500000000) (191427223/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2086787933/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2012326829/10000000000) := imul_px (-2086787933/10000000000) (-2012326829/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-888492081/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (154106059/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-535479643/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (145100589/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp165 rp166 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt164.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt164.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt164.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt164.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2085258211/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2145603437/10000000000) := imul_nn (2085258211/10000000000) (2145603437/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-232404319/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-189671151/5000000000) := imul_px (-232404319/5000000000) (-189671151/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (119676613/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (287463687/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1000288281/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (100530027/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp168 rp169 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt167.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt167.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt167.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt167.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1553288589/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1636906981/10000000000) := imul_nn (1553288589/10000000000) (1636906981/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (645567827/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1723239/12500000) := imul_nn (645567827/5000000000) (1723239/12500000) hp16 hs16 (by norm_num)
  have hS16 : (2750054719/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3936616477/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (290847373/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (789825627/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp171 rp172 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt170.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt170.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt170.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt170.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (15682429/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (108748373/10000000000) := imul_nn (15682429/5000000000) (108748373/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (15875463/80000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (81274833/400000000) := imul_nn (15875463/80000000) (81274833/400000000) hp17 hs17 (by norm_num)
  have hS17 : (2781419577/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (80907297/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (284410031/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3611522079/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp174 rp175 h1 h2
  have hx18r : (2560508081025431561/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (2560508081025431561/64000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (151311/65536) (153841/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (1265/65536) (by norm_num) hx18
  have hc18r : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53826257/80000000) := cos_encl2 _ (149/64) (isub (-7010092399/10000000000) (-53826257/80000000) (imul_py (-1373965431/2000000000) (-6868547369/10000000000) pt173.1 hd18.1 (by norm_num)) (imul_px (-35066311/2500000000) (35066311/2500000000) pt173.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (14798683/20000000) := sin_encl2 _ (149/64) (iadd (7132779907/10000000000) (14798683/20000000) (imul_nn (45408649/62500000) (7266737567/10000000000) pt173.2 hd18.1 (by norm_num)) (imul_nx (-132603933/10000000000) (132603933/10000000000) pt173.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-53826257/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (14798683/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1379219281/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1294214543/10000000000) := imul_px (-1379219281/10000000000) (-1294214543/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (171502683/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1455803131/10000000000) := imul_nn (171502683/1250000000) (1455803131/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (175275037/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2751150307/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (227956357/625000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (506732521/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-60181413/500000000) (-602507939/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (50485209439/10000000000) (35103845907/5000000000) hT hI18 (by norm_num)
  have e3 := icmul (-12412973529/5000000000) (-11647930887/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (24455634121/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (46309322101/10000000000) := iadd (24455634121/10000000000) (46309322101/10000000000) (iadd (49281581179/10000000000) (556841471/80000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (776358867/400000000) (38117133771/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-110847739/500000000) (-783599977/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (1543524147/625000000) (13102228179/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-5228284729/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (15637702199/10000000000) := isub (-5228284729/10000000000) (15637702199/10000000000) (isub (20976171629/10000000000) (40334088551/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (556107811/10000000000) (150852109/2500000000) hM hr18 (by norm_num)
  have u2 := imul_nn (4747810603/2500000000) (20170123947/10000000000) hT hi18 (by norm_num)
  have hY := iadd (19547350223/10000000000) (20773532383/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19109056201/10000000000) (-559820463/312500000) hT hr18 (by norm_num)
  have v2 := imul_py (-63691387/1000000000) (-73692559/1250000000) hM hi18 (by norm_num)
  have hYI := isub (-18519515729/10000000000) (-8638670473/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1922099955083/10000000000) (-959185199737/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17302246093/10000000000) (3896713257/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (49655657397/2000000000) (132549865903/5000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (2373905301/10000000000) (2836423681/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (125326096143/5000000000) (267936155487/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2687211029/10000000000) (-559820463/2500000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-279819913271/10000000000) (-131602268199/5000000000) hw hi18 (by norm_num)
  have hZI := isub (260517325369/10000000000) (277580631419/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3045858949/2000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (7555218431/2000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (577060559/1250000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (1309127779/500000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3045858949/2000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (577060559/1250000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (9/16) (73/128) (28375/2048) (1650439/8388608) (3045858949/2000000000) (577060559/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp176 rp177 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt125.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt125.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt125.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt125.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-829766191/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1318255879/2000000000) := imul_px (-829766191/1250000000) (-1318255879/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-239855461/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-56537789/500000000) := imul_px (-239855461/2000000000) (-56537789/500000000) hp2 hs2 (by norm_num)
  have hS2 : (420233809/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (681744121/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-239855461/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-56537789/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp178 rp179 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt128.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt128.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt128.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt128.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4723846711/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2323017391/5000000000) := imul_px (-4723846711/10000000000) (-2323017391/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2478272577/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1284780499/5000000000) := imul_nn (2478272577/10000000000) (1284780499/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1361976239/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1237314177/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (159874409/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (719402609/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp180 rp181 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt131.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt131.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt131.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt131.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (840609299/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (427804951/1000000000) := imul_nn (840609299/2000000000) (427804951/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (745515503/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1587363811/10000000000) := imul_nn (745515503/5000000000) (1587363811/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (177566891/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3040735333/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1385013139/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3026169029/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp182 rp183 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt134.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt134.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt134.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt134.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3831432969/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1879321991/5000000000) := imul_px (-3831432969/10000000000) (-1879321991/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1209181013/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-222655641/2000000000) := imul_px (-1209181013/10000000000) (-222655641/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-990362713/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-717908649/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (312169053/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (239111353/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp184 rp185 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt137.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt137.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt137.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt137.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3355774701/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3430167483/10000000000) := imul_nn (3355774701/10000000000) (3430167483/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1172067903/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-134470641/1250000000) := imul_px (-1172067903/10000000000) (-134470641/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (591352997/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1356129417/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (194388681/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (13080089/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp186 rp187 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-418987837/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-744179107/10000000000) := imul_px (-418987837/5000000000) (-744179107/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (313994971/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (128353059/400000000) := imul_nn (313994971/1000000000) (128353059/400000000) hp7 hs7 (by norm_num)
  have hS7 : (763718157/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1968079727/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (110272721/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4045952171/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp188 rp189 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt143.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt143.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt143.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt143.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1334084723/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2583458281/10000000000) := imul_px (-1334084723/5000000000) (-2583458281/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-390228249/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1463610031/10000000000) := imul_px (-390228249/2500000000) (-1463610031/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-285183283/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-307689277/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (491953519/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (129117107/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp190 rp191 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt146.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt146.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt146.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt146.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (377817353/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (6429253/40000000) := imul_nn (377817353/2500000000) (6429253/40000000) hp9 hc9 (by norm_num)
  have hi9 : (-601831069/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-580227671/2500000000) := imul_px (-601831069/2500000000) (-580227671/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (9263407/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (123991837/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2197551/50000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8169733/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp192 rp193 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt149.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt149.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt149.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt149.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (233527441/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1207537569/5000000000) := imul_nn (233527441/1000000000) (1207537569/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (232647951/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1257381157/10000000000) := imul_nn (232647951/2000000000) (1257381157/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (270581069/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1703504917/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (144745911/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1518812613/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp194 rp195 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt152.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt152.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt152.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt152.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-595859083/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-126840313/2500000000) := imul_px (-595859083/10000000000) (-126840313/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2430683203/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1247305037/5000000000) := imul_nn (2430683203/10000000000) (1247305037/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2109951607/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1449824291/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1577206379/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4013422687/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp196 rp197 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt155.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt155.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt155.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt155.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2404152823/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-586567091/2500000000) := imul_px (-2404152823/10000000000) (-586567091/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (19121453/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (195449617/5000000000) := imul_nn (19121453/625000000) (195449617/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2298447/78125000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (276690109/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1730178003/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4404321921/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp198 rp199 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt158.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt158.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt158.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt158.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1354814899/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-158089843/1250000000) := imul_px (-1354814899/10000000000) (-158089843/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-120207107/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1841031569/10000000000) := imul_px (-120207107/625000000) (-1841031569/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-329803223/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-355669263/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (768521147/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (160205647/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp200 rp201 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt161.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt161.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt161.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt161.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (106101457/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (937604189/10000000000) := imul_nn (106101457/1250000000) (937604189/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-63881363/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-197126233/1000000000) := imul_px (-63881363/312500000) (-197126233/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-800204459/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (226265663/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-253580661/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (296014011/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp202 rp203 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt164.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt164.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt164.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt164.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2041604523/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1050343213/5000000000) := imul_nn (2041604523/10000000000) (1050343213/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-455078129/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-92850247/2500000000) := imul_px (-455078129/10000000000) (-92850247/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (4849219/39062500) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2326952089/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-962239451/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (110313517/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp204 rp205 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt167.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt167.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt167.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt167.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (760002481/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1601831377/10000000000) := imul_nn (760002481/5000000000) (1601831377/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1263469399/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1349050781/10000000000) := imul_nn (1263469399/10000000000) (1349050781/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1380702513/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1964391733/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (75307487/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (313935563/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp206 rp207 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt170.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt170.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt170.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt170.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (30678239/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (26591929/2500000000) := imul_nn (30678239/10000000000) (26591929/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1940990983/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (397478053/2000000000) := imul_nn (1940990983/10000000000) (397478053/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (558416653/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2017575591/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2242220931/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (44463351/125000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-216731753/1250000000) (-1177910127/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (1241454667/400000000) (1971324351/400000000) hT hI17 (by norm_num)
  have e3 := icmul (521530063/10000000000) (452062793/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (14912021357/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (2495672491/500000000) := iadd (14912021357/5000000000) (2495672491/500000000) (iadd (29302512651/10000000000) (6013149831/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9661862353/2500000000) (3494183801/625000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1528427691/10000000000) (-189187391/2000000000) hM hI17 (by norm_num)
  have f3 := icmul (32996846711/10000000000) (6757126901/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (2903875931/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (6109630449/2500000000) := isub (2903875931/5000000000) (6109630449/2500000000) (isub (39593386367/10000000000) (57435368507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-22852439/5000000000) (-6471191/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (13433401461/5000000000) (13767626653/5000000000) hT hi17 (by norm_num)
  have hY := iadd (6705274511/2500000000) (6880577731/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13270061/312500000) (368430657/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-170791351/2000000000) (-81885557/1000000000) hM hi17 (by norm_num)
  have hYI := isub (621748761/5000000000) (2327679383/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124206543/500000000) (-2406005859/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-384417793751/2000000000) (-959179706573/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3893005371/2000000000) (21648406983/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-5111205339/2500000000) (-735648607/1250000000) hw hr17 (by norm_num)
  have g2 := imul_nn (23613401/62500000) (430238333/1000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-4166669299/2500000000) (-791402763/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (29857637/5000000000) (230269161/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-381994090497/10000000000) (-186175916153/5000000000) hw hi17 (by norm_num)
  have hZI := isub (18620577379/500000000) (191112179829/5000000000) g3 g4 (by norm_num)
  have hPR2 : (15981187853/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (9123785487/2500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6469458971/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (25690421857/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15981187853/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6469458971/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (73/128) (37/64) (28375/2048) (3334109/16777216) (15981187853/10000000000) (6469458971/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp126 rp127 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt208.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt208.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt208.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt208.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-41649853/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6616164053/10000000000) := imul_px (-41649853/62500000) (-6616164053/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-158110299/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1194618083/10000000000) := imul_px (-158110299/1250000000) (-1194618083/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (20850147/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3383835947/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-158110299/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1194618083/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp129 rp130 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt209.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt209.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt209.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt209.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4800575273/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4723630667/10000000000) := imul_px (-4800575273/10000000000) (-4723630667/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (607739913/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2521408177/10000000000) := imul_nn (607739913/2500000000) (2521408177/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1464551753/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-8373717/62500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (58303863/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (663395047/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp132 rp133 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt210.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt210.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt210.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt210.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (843796253/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (859055079/2000000000) := imul_nn (843796253/2000000000) (859055079/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (396816281/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1683171741/10000000000) := imul_nn (396816281/2500000000) (1683171741/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (344303689/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (118219227/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (172083899/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (601992367/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp135 rp136 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt211.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt211.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt211.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt211.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1927299331/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1889619089/5000000000) := imul_px (-1927299331/5000000000) (-1889619089/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-653667457/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1209082577/10000000000) := imul_px (-653667457/5000000000) (-1209082577/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-22003383/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-823757503/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (144600747/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (900439629/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp138 rp139 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt212.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt212.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt212.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt212.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3429409313/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (218980707/625000000) := imul_nn (3429409313/10000000000) (218980707/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-221605393/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-126201197/1250000000) := imul_px (-221605393/2000000000) (-126201197/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2329240163/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2679933809/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (67596101/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (395634841/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp141 rp142 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt213.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt213.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt213.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt213.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-934768987/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-837879257/10000000000) := imul_px (-934768987/10000000000) (-837879257/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (633032753/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (647433961/2000000000) := imul_nn (633032753/2000000000) (647433961/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (174308897/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (230256819/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (350314427/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4028439487/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp144 rp145 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt214.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt214.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt214.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt214.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1334815451/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-516400173/2000000000) := imul_px (-1334815451/5000000000) (-516400173/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-414761731/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-389944817/2500000000) := imul_px (-414761731/2500000000) (-389944817/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-637579863/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-739946313/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (922048673/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2468660219/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp147 rp148 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt215.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt215.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt215.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt215.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1606370961/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (851709383/5000000000) := imul_nn (1606370961/10000000000) (851709383/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1201381377/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1156995663/5000000000) := imul_px (-1201381377/5000000000) (-1156995663/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (66242247/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (963472453/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8729147/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (154668893/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp150 rp151 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt216.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt216.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt216.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt216.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1169234701/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2421331157/10000000000) := imul_nn (1169234701/5000000000) (2421331157/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (628408147/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1352991587/10000000000) := imul_nn (628408147/5000000000) (1352991587/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2669680637/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (338480361/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (349075443/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4711439/31250000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp153 rp154 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt217.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt217.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt217.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt217.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-686997569/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-297879573/5000000000) := imul_px (-686997569/10000000000) (-297879573/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1228235367/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (630952353/2500000000) := imul_nn (1228235367/5000000000) (630952353/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (495670767/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (174315279/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (157731081/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1007867473/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp156 rp157 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt218.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt218.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt218.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt218.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2460362271/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2403780517/10000000000) := imul_px (-2460362271/10000000000) (-2403780517/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (4665103/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (79611337/2500000000) := imul_nn (4665103/200000000) (79611337/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-477679203/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (385263947/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (338787677/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (108747881/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp159 rp160 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt219.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt219.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt219.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt219.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-32928323/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-153071199/1250000000) := imul_px (-32928323/250000000) (-153071199/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1002817957/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-384540733/2000000000) := imul_px (-1002817957/5000000000) (-384540733/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1794812123/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-167861129/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (172780107/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (97088463/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp162 rp163 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt220.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt220.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt220.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt220.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (936939283/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (41106001/400000000) := imul_nn (936939283/10000000000) (41106001/400000000) hp14 hc14 (by norm_num)
  have hi14 : (-8026599/39062500) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1978685627/10000000000) := imul_px (-8026599/39062500) (-1978685627/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-21446821/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (9417219/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-84071061/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (112131487/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp165 rp166 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt221.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt221.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt221.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt221.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (262521323/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2158030713/10000000000) := imul_nn (262521323/1250000000) (2158030713/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-194238227/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-60874481/2000000000) := imul_px (-194238227/5000000000) (-60874481/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (77643609/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2346375093/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-530522471/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (144153543/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp168 rp169 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (314688819974108567/8192000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (187445/262144) (197067/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (751/1024) (4811/262144) (by norm_num) hx16
  have hc16r : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1887972313/2500000000) := cos_encl2 _ (751/1024) (isub (3652467709/5000000000) (1887972313/2500000000) (imul_nn (3713893391/5000000000) (116078717/156250000) pt222.1 hd16.1 (by norm_num)) (imul_px (-30712841/2500000000) (30712841/2500000000) pt222.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6830323561/10000000000) := sin_encl2 _ (751/1024) (iadd (1280569/1953125) (6830323561/10000000000) (imul_nn (3346427381/5000000000) (6693982079/10000000000) pt222.2 hd16.1 (by norm_num)) (imul_px (-68170741/5000000000) (68170741/5000000000) pt222.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1887972313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6830323561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1502766143/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (396897603/2500000000) := imul_nn (1502766143/10000000000) (396897603/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1348801271/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1435899791/10000000000) := imul_nn (1348801271/10000000000) (1435899791/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2745063887/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (786793101/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (287756329/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (790026667/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp171 rp172 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (160784857275136913/4096000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1669817/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3223/2048) (19641/1048576) (by norm_num) hx17
  have hc17r : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (78987069/5000000000) := cos_encl2 _ (3223/2048) (isub (-43330349/2000000000) (78987069/5000000000) (imul_py (-14670689/5000000000) (-29336229/10000000000) pt223.1 hd17.1 (by norm_num)) (imul_px (-187310367/10000000000) (187310367/10000000000) pt223.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250063319/1250000000) := sin_encl2 _ (3223/2048) (iadd (999765309/1000000000) (1250063319/1250000000) (imul_nn (9998202687/10000000000) (1999991391/2000000000) pt223.2 hd17.1 (by norm_num)) (imul_nx (-549597/10000000000) (549597/10000000000) pt223.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (78987069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250063319/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-44018479/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (16048293/5000000000) := imul_px (-44018479/10000000000) (16048293/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (124175903/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (507966231/2500000000) := imul_nn (124175903/625000000) (507966231/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (84407669/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3966062091/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2274570777/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1805959129/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp174 rp175 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (82014298630276981/2048000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615233/262144) (625343/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2423/1024) (5055/262144) (by norm_num) hx18
  have hc18r : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3502615113/5000000000) := cos_encl2 _ (2423/1024) (isub (-3638259891/5000000000) (-3502615113/5000000000) (imul_py (-1785384723/2500000000) (-1785052779/2500000000) pt224.1 hd18.1 (by norm_num)) (imul_px (-13498089/1000000000) (13498089/1000000000) pt224.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7137599703/10000000000) := sin_encl2 _ (2423/1024) (iadd (1372174693/2000000000) (7137599703/10000000000) (imul_nn (874823233/1250000000) (874985913/1250000000) pt224.2 hd18.1 (by norm_num)) (imul_nx (-137712399/10000000000) (137712399/10000000000) pt224.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3502615113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7137599703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-286327649/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-336871681/2500000000) := imul_px (-286327649/2000000000) (-336871681/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (1319719069/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (280861209/2000000000) := imul_nn (1319719069/10000000000) (280861209/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (1269407163/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2618575367/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1797144923/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5016224303/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp226 rp227 h1 h2
  have hx19r : (668387648270568273/16384000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5226747242894417317/128000000000000000) := imul_nn (668387648270568273/16384000000000000) (5226747242894417317/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1622991/524288) (1643569/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1595/512) (10289/524288) (by norm_num) hx19
  have hc19r : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989429291/10000000000) := cos_encl2 _ (1595/512) (isub (-625106159/625000000) (-9989429291/10000000000) (imul_py (-9996526407/10000000000) (-2498650357/2500000000) pt225.1 hd19.1 (by norm_num)) (imul_px (-5172137/10000000000) (5172137/10000000000) pt225.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (459731199/10000000000) := sin_encl2 _ (1595/512) (iadd (67322581/10000000000) (459731199/10000000000) (imul_nn (131750757/5000000000) (131776133/5000000000) pt225.2 hd19.1 (by norm_num)) (imul_nx (-196178933/10000000000) (196178933/10000000000) pt225.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9989429291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (459731199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-19088649/100000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-931582223/5000000000) := imul_px (-19088649/100000000) (-931582223/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (12556577/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (21935393/2500000000) := imul_nn (12556577/10000000000) (21935393/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-639457737/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (755410921/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3606846423/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (40831727/80000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-165246139/5000000000) (6994069/250000000) hM hS19 (by norm_num)
  have e2 := imul_nn (6246598343/1250000000) (17695659031/2500000000) hT hI19 (by norm_num)
  have e3 := icmul (-362684331/100000000) (-17700062237/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (6686930683/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (3566227441/1000000000) := iadd (6686930683/5000000000) (3566227441/1000000000) (iadd (24821147233/5000000000) (17765599721/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1108513101/1250000000) (2619040647/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2232985071/10000000000) (-774908411/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (238574963/10000000000) (416772467/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-4492688927/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1558821587/1250000000) := isub (-4492688927/5000000000) (1558821587/1250000000) (isub (-3659143993/5000000000) (12709147659/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (100072309/1250000000) (417564197/5000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (173971129/10000000000) (304203629/2500000000) hT hi19 (by norm_num)
  have hY := iadd (974549601/10000000000) (205194291/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26472451607/10000000000) (-25814107009/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-19193469/5000000000) (-1348851/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-26467056203/10000000000) (-25775720071/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1925754861833/10000000000) (-1922021830081/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3463745117/2000000000) (19502105713/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (11190758557/312500000) (5743759159/156250000) hw hr19 (by norm_num)
  have g2 := imul_nn (21746391/10000000000) (85557271/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (71625204043/2000000000) (183885850359/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-930672127/2500000000) (-201672711/625000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-16896875887/10000000000) (-241340151/1000000000) hw hi19 (by norm_num)
  have hZI := isub (-654643499/5000000000) (13670112511/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13918618069/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (18394016693/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1948369847/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (3220507179/1250000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13918618069/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1948369847/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (9/16) (73/128) (14201/1024) (200125/1048576) (13918618069/10000000000) (1948369847/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp176 rp177 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt208.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt208.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt208.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt208.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6627987331/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3290216453/5000000000) := imul_px (-6627987331/10000000000) (-3290216453/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1258051329/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-74260403/625000000) := imul_px (-1258051329/10000000000) (-74260403/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3372012669/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1709783547/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1258051329/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-74260403/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp178 rp179 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt209.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt209.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt209.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt209.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2379774313/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1170815327/2500000000) := imul_px (-2379774313/5000000000) (-1170815327/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2410184047/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1249929867/5000000000) := imul_nn (2410184047/10000000000) (1249929867/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1387535957/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-631847107/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (576066359/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (655846643/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp180 rp181 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt210.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt210.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt210.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt210.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2086767139/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2124503463/5000000000) := imul_nn (2086767139/5000000000) (2124503463/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (785083529/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (416260177/2500000000) := imul_nn (785083529/5000000000) (416260177/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2785998321/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (373164089/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (21267967/78125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1488366997/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp182 rp183 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt211.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt211.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt211.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt211.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3806435729/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1866008333/5000000000) := imul_px (-3806435729/10000000000) (-1866008333/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-645499929/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-149246889/1250000000) := imul_px (-645499929/5000000000) (-149246889/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-31888669/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-373351977/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (715649959/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (891379441/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp184 rp185 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt212.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt212.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt212.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt212.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3381737911/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (690997619/2000000000) := imul_nn (3381737911/10000000000) (690997619/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1092624787/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-497787617/5000000000) := imul_px (-1092624787/10000000000) (-497787617/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2361300503/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2708284141/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (338675131/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (24599489/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp186 rp187 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt213.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt213.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt213.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt213.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-460332817/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-165047569/2000000000) := imul_px (-460332817/5000000000) (-165047569/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1558704849/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1594164457/5000000000) := imul_nn (1558704849/5000000000) (1594164457/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1440634869/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (235380787/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3456084829/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1987756281/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp188 rp189 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt214.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt214.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt214.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt214.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-328326399/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-635098359/2500000000) := imul_px (-328326399/1250000000) (-635098359/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-204039031/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-76732217/500000000) := imul_px (-204039031/1250000000) (-76732217/500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1185976323/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-32867357/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1823772581/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1220434111/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp190 rp191 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt215.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt215.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt215.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt215.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1579031629/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (334885557/2000000000) := imul_nn (1579031629/10000000000) (334885557/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1180934717/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2274608781/10000000000) := imul_px (-1180934717/5000000000) (-2274608781/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (196527653/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (203416129/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-538096853/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (166259441/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp192 rp193 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt216.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt216.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt216.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt216.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1148389579/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2378163309/10000000000) := imul_nn (1148389579/5000000000) (2378163309/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1234409767/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (664435127/5000000000) := imul_nn (1234409767/10000000000) (664435127/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (84057327/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1697621977/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (348156457/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (299025939/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp194 rp195 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt217.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt217.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt217.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt217.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-337123703/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-292351151/5000000000) := imul_px (-337123703/5000000000) (-292351151/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1205440239/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (619242347/2500000000) := imul_nn (1205440239/5000000000) (619242347/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1007793529/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (702635413/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (194199587/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3972099083/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp196 rp197 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt218.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt218.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt218.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt218.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-603264753/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-235756521/1000000000) := imul_px (-603264753/2500000000) (-235756521/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (45754113/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (156161437/5000000000) := imul_nn (45754113/2000000000) (156161437/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-198735977/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (226488221/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3335963957/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4284421957/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp198 rp199 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt219.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt219.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt219.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt219.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1291001857/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-150034393/1250000000) := imul_px (-1291001857/10000000000) (-150034393/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1965845397/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-942279407/5000000000) := imul_px (-1965845397/10000000000) (-942279407/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1688473811/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-373649351/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8563241/62500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2399863143/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp200 rp201 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt220.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt220.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt220.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt220.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (458909827/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1006679147/10000000000) := imul_nn (458909827/5000000000) (1006679147/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2012877603/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1938307627/10000000000) := imul_px (-2012877603/10000000000) (-1938307627/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-770654157/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (51876089/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-642759043/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (115388879/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp202 rp203 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt221.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt221.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt221.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt221.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1028102357/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (264106693/1250000000) := imul_nn (1028102357/5000000000) (264106693/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-95085979/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-298000543/10000000000) := imul_px (-95085979/2500000000) (-298000543/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1285550557/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2372233989/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1023102959/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (163554973/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp204 rp205 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (314688819974108567/8192000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (187445/262144) (197067/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (751/1024) (4811/262144) (by norm_num) hx16
  have hc16r : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1887972313/2500000000) := cos_encl2 _ (751/1024) (isub (3652467709/5000000000) (1887972313/2500000000) (imul_nn (3713893391/5000000000) (116078717/156250000) pt222.1 hd16.1 (by norm_num)) (imul_px (-30712841/2500000000) (30712841/2500000000) pt222.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6830323561/10000000000) := sin_encl2 _ (751/1024) (iadd (1280569/1953125) (6830323561/10000000000) (imul_nn (3346427381/5000000000) (6693982079/10000000000) pt222.2 hd16.1 (by norm_num)) (imul_px (-68170741/5000000000) (68170741/5000000000) pt222.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1887972313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6830323561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1470565103/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1553571563/10000000000) := imul_nn (1470565103/10000000000) (1553571563/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (659949683/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (351282841/2500000000) := imul_nn (659949683/5000000000) (351282841/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (137805783/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (245362847/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (296796407/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1568686337/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp206 rp207 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (160784857275136913/4096000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1669817/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3223/2048) (19641/1048576) (by norm_num) hx17
  have hc17r : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (78987069/5000000000) := cos_encl2 _ (3223/2048) (isub (-43330349/2000000000) (78987069/5000000000) (imul_py (-14670689/5000000000) (-29336229/10000000000) pt223.1 hd17.1 (by norm_num)) (imul_px (-187310367/10000000000) (187310367/10000000000) pt223.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250063319/1250000000) := sin_encl2 _ (3223/2048) (iadd (999765309/1000000000) (1250063319/1250000000) (imul_nn (9998202687/10000000000) (1999991391/2000000000) pt223.2 hd17.1 (by norm_num)) (imul_nx (-549597/10000000000) (549597/10000000000) pt223.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (78987069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250063319/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-43054851/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (6278789/2000000000) := imul_px (-43054851/10000000000) (6278789/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (97166021/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1987384493/10000000000) := imul_nn (97166021/500000000) (1987384493/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2713060809/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3957199497/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2240116827/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (355607083/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp228 rp229 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (82014298630276981/2048000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615233/262144) (625343/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2423/1024) (5055/262144) (by norm_num) hx18
  have hc18r : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3502615113/5000000000) := cos_encl2 _ (2423/1024) (isub (-3638259891/5000000000) (-3502615113/5000000000) (imul_py (-1785384723/2500000000) (-1785052779/2500000000) pt224.1 hd18.1 (by norm_num)) (imul_px (-13498089/1000000000) (13498089/1000000000) pt224.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7137599703/10000000000) := sin_encl2 _ (2423/1024) (iadd (1372174693/2000000000) (7137599703/10000000000) (imul_nn (874823233/1250000000) (874985913/1250000000) pt224.2 hd18.1 (by norm_num)) (imul_nx (-137712399/10000000000) (137712399/10000000000) pt224.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3502615113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7137599703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-349918157/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-263480031/2000000000) := imul_px (-349918157/2500000000) (-263480031/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (1290252493/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1372950701/10000000000) := imul_nn (1290252493/10000000000) (1372950701/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1313388181/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1319899671/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (88259233/250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4929021531/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp230 rp231 h1 h2
  have hx19r : (668387648270568273/16384000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5226747242894417317/128000000000000000) := imul_nn (668387648270568273/16384000000000000) (5226747242894417317/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1622991/524288) (1643569/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1595/512) (10289/524288) (by norm_num) hx19
  have hc19r : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989429291/10000000000) := cos_encl2 _ (1595/512) (isub (-625106159/625000000) (-9989429291/10000000000) (imul_py (-9996526407/10000000000) (-2498650357/2500000000) pt225.1 hd19.1 (by norm_num)) (imul_px (-5172137/10000000000) (5172137/10000000000) pt225.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (459731199/10000000000) := sin_encl2 _ (1595/512) (iadd (67322581/10000000000) (459731199/10000000000) (imul_nn (131750757/5000000000) (131776133/5000000000) pt225.2 hd19.1 (by norm_num)) (imul_nx (-196178933/10000000000) (196178933/10000000000) pt225.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9989429291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (459731199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-186545581/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-227599327/1250000000) := imul_px (-186545581/1000000000) (-227599327/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (1227103/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (4287313/500000000) := imul_nn (1227103/1000000000) (4287313/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-552067629/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (409502363/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (70852807/200000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5014767791/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-175958047/5000000000) (2965207/125000000) hM hS19 (by norm_num)
  have e2 := imul_nn (49083212857/10000000000) (69545622461/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-3544366039/1000000000) (-4324387213/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (13287636373/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (35187741317/10000000000) := iadd (13287636373/10000000000) (35187741317/10000000000) (iadd (48731296763/10000000000) (69782839021/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7656164453/10000000000) (11358091909/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-538695759/2500000000) (-1494551397/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (23314957/1000000000) (81458947/500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-1947697999/2500000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (106237803/80000000) := isub (-1947697999/2500000000) (106237803/80000000) (isub (-24068801/39062500) (2702574989/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (48009233/625000000) (200390761/2500000000) hM hr19 (by norm_num)
  have u2 := imul_nn (1062593/62500000) (594571601/5000000000) hT hi19 (by norm_num)
  have hY := iadd (58635163/625000000) (995353123/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1034817889/400000000) (-12613536921/5000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-36844097/10000000000) (-129421/250000000) hM hi19 (by norm_num)
  have hYI := isub (-5173054077/2000000000) (-5038045949/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124206543/500000000) (-2406005859/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-385148775101/2000000000) (-1922010843753/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4870891571/2500000000) (5417251587/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (349958699619/10000000000) (179619505057/5000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (11954171/5000000000) (92901813/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (349982607961/10000000000) (17971240687/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4042257379/10000000000) (-3547557259/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-3302506701/2000000000) (-294813159/1250000000) hw hi19 (by norm_num)
  have hZI := isub (-1683752107/10000000000) (6482488123/5000000000) g3 g4 (by norm_num)
  have hPR2 : (432102959/312500000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (7259016927/2000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2398468999/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (26269224499/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (432102959/312500000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2398468999/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (73/128) (37/64) (14201/1024) (97787/524288) (432102959/312500000) (2398468999/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_H_c32
end EM

#print axioms EM.RB2_H_c32.tile0
#print axioms EM.RB2_H_c32.tile1
#print axioms EM.RB2_H_c32.tile2
#print axioms EM.RB2_H_c32.tile3
#print axioms EM.RB2_H_c32.tile4
#print axioms EM.RB2_H_c32.tile5
#print axioms EM.RB2_H_c32.tile6
#print axioms EM.RB2_H_c32.tile7
#print axioms EM.RB2_H_c32.tile8
#print axioms EM.RB2_H_c32.tile9
