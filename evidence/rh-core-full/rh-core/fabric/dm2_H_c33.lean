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
namespace RB2_H_c33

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

theorem pt0 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 75 128 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 74 128 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1760761681/2000000000) ≤ Real.cos (2711/1024) ∧ Real.cos (2711/1024) ≤ (-2200952101/2500000000)) ∧ ((296417131/625000000) ≤ Real.sin (2711/1024) ∧ Real.sin (2711/1024) ≤ (4742674097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 75 128 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 74 128 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2350018329/2500000000) ≤ Real.cos (713/2048) ∧ Real.cos (713/2048) ≤ (9400073317/10000000000)) ∧ ((1705771207/5000000000) ≤ Real.sin (713/2048) ∧ Real.sin (713/2048) ≤ (682308483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 75 128 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 74 128 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4781263587/5000000000) ≤ Real.cos (3521/1024) ∧ Real.cos (3521/1024) ≤ (-9562527173/10000000000)) ∧ ((-2925418613/10000000000) ≤ Real.sin (3521/1024) ∧ Real.sin (3521/1024) ≤ (-731354653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 75 128 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 74 128 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9492963/10000000) ≤ Real.cos (12213/2048) ∧ Real.cos (12213/2048) ≤ (9492963001/10000000000)) ∧ ((-3143827837/10000000000) ≤ Real.sin (12213/2048) ∧ Real.sin (12213/2048) ≤ (-785956959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 75 128 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 74 128 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 75 128 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 74 128 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 75 128 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 74 128 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 75 128 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 74 128 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((222757021/250000000) ≤ Real.cos (965/2048) ∧ Real.cos (965/2048) ≤ (8910280841/10000000000)) ∧ ((4539481837/10000000000) ≤ Real.sin (965/2048) ∧ Real.sin (965/2048) ≤ (2269740919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 75 128 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 74 128 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-136527269/625000000) ≤ Real.cos (917/512) ∧ Real.cos (917/512) ≤ (-2184436303/10000000000)) ∧ ((1951699137/2000000000) ≤ Real.sin (917/512) ∧ Real.sin (917/512) ≤ (4879247843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 75 128 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 74 128 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 75 128 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 74 128 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 75 128 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 74 128 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 75 128 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 74 128 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 75 128 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 74 128 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 75 128 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 74 128 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((34656573/1000000000) ≤ Real.cos (1573/1024) ∧ Real.cos (1573/1024) ≤ (346565731/10000000000)) ∧ ((1998798561/2000000000) ≤ Real.sin (1573/1024) ∧ Real.sin (1573/1024) ≤ (4996996403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 75 128 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 74 128 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 76 128 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 75 128 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 76 128 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 75 128 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 76 128 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 75 128 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 76 128 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 75 128 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 76 128 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 75 128 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 76 128 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 75 128 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 76 128 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 75 128 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 76 128 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 75 128 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 76 128 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 75 128 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 76 128 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 75 128 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 76 128 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 75 128 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 76 128 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 75 128 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 76 128 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 75 128 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 76 128 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 75 128 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 76 128 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((16:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 16 (by norm_num) (75/128) 75 128 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9832813567/10000000000) ≤ Real.cos (6809/2048) ∧ Real.cos (6809/2048) ≤ (-4916406783/5000000000)) ∧ ((-1820927611/10000000000) ≤ Real.sin (6809/2048) ∧ Real.sin (6809/2048) ≤ (-182092761/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-2218083539/2500000000) ≤ Real.cos (1363/512) ∧ Real.cos (1363/512) ≤ (-1774466831/2000000000)) ∧ ((2306603923/5000000000) ≤ Real.sin (1363/512) ∧ Real.sin (1363/512) ≤ (4613207847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((9335158779/10000000000) ≤ Real.cos (751/2048) ∧ Real.cos (751/2048) ≤ (466757939/500000000)) ∧ ((358536059/1000000000) ≤ Real.sin (751/2048) ∧ Real.sin (751/2048) ≤ (3585360591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((9564032519/10000000000) ≤ Real.cos (12261/2048) ∧ Real.cos (12261/2048) ≤ (239100813/250000000)) ∧ ((-2920493447/10000000000) ≤ Real.sin (12261/2048) ∧ Real.sin (12261/2048) ≤ (-1460246723/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-1333772767/5000000000) ≤ Real.cos (1885/1024) ∧ Real.cos (1885/1024) ≤ (-2667545533/10000000000)) ∧ ((9637644983/10000000000) ≤ Real.sin (1885/1024) ∧ Real.sin (1885/1024) ≤ (1204705623/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-8526219381/10000000000) ≤ Real.cos (945/256) ∧ Real.cos (945/256) ≤ (-426310969/500000000)) ∧ ((-5225283063/10000000000) ≤ Real.sin (945/256) ∧ Real.sin (945/256) ≤ (-2612641531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((5743662673/10000000000) ≤ Real.cos (1363/256) ∧ Real.cos (1363/256) ≤ (2871831337/5000000000)) ∧ ((-8185984309/10000000000) ≤ Real.sin (1363/256) ∧ Real.sin (1363/256) ≤ (-2046496077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-993646617/1000000000) ≤ Real.cos (6203/2048) ∧ Real.cos (6203/2048) ≤ (-9936466169/10000000000)) ∧ ((22509021/200000000) ≤ Real.sin (6203/2048) ∧ Real.sin (6203/2048) ≤ (1125451051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-5431677857/10000000000) ≤ Real.cos (8475/2048) ∧ Real.cos (8475/2048) ≤ (-169739933/312500000)) ∧ ((-8396241759/10000000000) ≤ Real.sin (8475/2048) ∧ Real.sin (8475/2048) ≤ (-4198120879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((547236647/1250000000) ≤ Real.cos (10579/2048) ∧ Real.cos (10579/2048) ≤ (4377893177/10000000000)) ∧ ((-280961747/312500000) ≤ Real.sin (10579/2048) ∧ Real.sin (10579/2048) ≤ (-8990775903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((9870490307/10000000000) ≤ Real.cos (6269/1024) ∧ Real.cos (6269/1024) ≤ (2467622577/2500000000)) ∧ ((-802094303/5000000000) ≤ Real.sin (6269/1024) ∧ Real.sin (6269/1024) ≤ (-320837721/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((7429037887/10000000000) ≤ Real.cos (751/1024) ∧ Real.cos (751/1024) ≤ (116078717/156250000)) ∧ ((3346991039/5000000000) ≤ Real.sin (751/1024) ∧ Real.sin (751/1024) ≤ (6693982079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-14670689/5000000000) ≤ Real.cos (3223/2048) ∧ Real.cos (3223/2048) ≤ (-29341377/10000000000)) ∧ ((4999978477/5000000000) ≤ Real.sin (3223/2048) ∧ Real.sin (3223/2048) ≤ (1999991391/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-1785384723/2500000000) ≤ Real.cos (2423/1024) ∧ Real.cos (2423/1024) ≤ (-7141538891/10000000000)) ∧ ((6999887303/10000000000) ≤ Real.sin (2423/1024) ∧ Real.sin (2423/1024) ≤ (874985913/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 75 128 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 74 128 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 76 128 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((17:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3189731/16777216) :=
  rpow_hi 17 (by norm_num) (75/128) 75 128 (3189731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-4460688621/5000000000) ≤ Real.cos (2737/1024) ∧ Real.cos (2737/1024) ≤ (-8921377241/10000000000)) ∧ ((903527047/2000000000) ≤ Real.sin (2737/1024) ∧ Real.sin (2737/1024) ≤ (1129408809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((9285269253/10000000000) ≤ Real.cos (779/2048) ∧ Real.cos (779/2048) ≤ (4642634627/5000000000)) ∧ ((742530131/2000000000) ≤ Real.sin (779/2048) ∧ Real.sin (779/2048) ≤ (116020333/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-9447408083/10000000000) ≤ Real.cos (3559/1024) ∧ Real.cos (3559/1024) ≤ (-4723704041/5000000000)) ∧ ((-409772813/1250000000) ≤ Real.sin (3559/1024) ∧ Real.sin (3559/1024) ≤ (-3278182503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((4807615843/5000000000) ≤ Real.cos (6149/1024) ∧ Real.cos (6149/1024) ≤ (9615231687/10000000000)) ∧ ((-549447709/2000000000) ≤ Real.sin (6149/1024) ∧ Real.sin (6149/1024) ≤ (-171702409/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-712645039/2500000000) ≤ Real.cos (3809/2048) ∧ Real.cos (3809/2048) ≤ (-570116031/2000000000)) ∧ ((1198137831/1250000000) ≤ Real.sin (3809/2048) ∧ Real.sin (3809/2048) ≤ (9585102649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-2104318723/2500000000) ≤ Real.cos (3801/1024) ∧ Real.cos (3801/1024) ≤ (-8417274891/10000000000)) ∧ ((-2699513077/5000000000) ≤ Real.sin (3801/1024) ∧ Real.sin (3801/1024) ≤ (-5399026153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((5922129561/10000000000) ≤ Real.cos (10949/2048) ∧ Real.cos (10949/2048) ≤ (2961064781/5000000000)) ∧ ((-8057814931/10000000000) ≤ Real.sin (10949/2048) ∧ Real.sin (10949/2048) ≤ (-805781493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 73 128 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 72 128 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-1359635751/5000000000) ≤ Real.cos (3781/2048) ∧ Real.cos (3781/2048) ≤ (-2719271501/10000000000)) ∧ ((9623178399/10000000000) ≤ Real.sin (3781/2048) ∧ Real.sin (3781/2048) ≤ (12028973/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 73 128 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 72 128 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-4980489561/5000000000) ≤ Real.cos (6253/2048) ∧ Real.cos (6253/2048) ≤ (-9960979121/10000000000)) ∧ ((882550249/10000000000) ≤ Real.sin (6253/2048) ∧ Real.sin (6253/2048) ≤ (3530201/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 73 128 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 72 128 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-5216764173/10000000000) ≤ Real.cos (8527/2048) ∧ Real.cos (8527/2048) ≤ (-1304191043/2500000000)) ∧ ((-8531434321/10000000000) ≤ Real.sin (8527/2048) ∧ Real.sin (8527/2048) ≤ (-106642929/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 73 128 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 72 128 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((1153351363/2500000000) ≤ Real.cos (10633/2048) ∧ Real.cos (10633/2048) ≤ (4613405453/10000000000)) ∧ ((-8872231407/10000000000) ≤ Real.sin (10633/2048) ∧ Real.sin (10633/2048) ≤ (-4436115703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 73 128 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 72 128 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((9910007201/10000000000) ≤ Real.cos (12593/2048) ∧ Real.cos (12593/2048) ≤ (4955003601/5000000000)) ∧ ((-10708523/80000000) ≤ Real.sin (12593/2048) ∧ Real.sin (12593/2048) ≤ (-669282687/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 73 128 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 72 128 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((3621622511/5000000000) ≤ Real.cos (779/1024) ∧ Real.cos (779/1024) ≤ (7243245023/10000000000)) ∧ ((1378918439/2000000000) ≤ Real.sin (779/1024) ∧ Real.sin (779/1024) ≤ (1723648049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (73/128) 73 128 (3451397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 72 128 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-4905399951/5000000000) ≤ Real.cos (6833/2048) ∧ Real.cos (6833/2048) ≤ (-9810799901/10000000000)) ∧ ((-968014113/5000000000) ≤ Real.sin (6833/2048) ∧ Real.sin (6833/2048) ≤ (-77441129/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((4625213313/5000000000) ≤ Real.cos (399/1024) ∧ Real.cos (399/1024) ≤ (9250426627/10000000000)) ∧ ((1899316141/5000000000) ≤ Real.sin (399/1024) ∧ Real.sin (399/1024) ≤ (3798632283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-1176456103/1250000000) ≤ Real.cos (1785/512) ∧ Real.cos (1785/512) ≤ (-9411648823/10000000000)) ∧ ((-3379477241/10000000000) ≤ Real.sin (1785/512) ∧ Real.sin (1785/512) ≤ (-84486931/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((2411691233/2500000000) ≤ Real.cos (6161/1024) ∧ Real.cos (6161/1024) ≤ (9646764933/10000000000)) ∧ ((-329296749/1250000000) ≤ Real.sin (6161/1024) ∧ Real.sin (6161/1024) ≤ (-2634373991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-2972033049/10000000000) ≤ Real.cos (3835/2048) ∧ Real.cos (3835/2048) ≤ (-371504131/1250000000)) ∧ ((2387035551/2500000000) ≤ Real.sin (3835/2048) ∧ Real.sin (3835/2048) ≤ (1909628441/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-8339982533/10000000000) ≤ Real.cos (7631/2048) ∧ Real.cos (7631/2048) ≤ (-2084995633/2500000000)) ∧ ((-1379417707/2500000000) ≤ Real.sin (7631/2048) ∧ Real.sin (7631/2048) ≤ (-5517670827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((3017815977/5000000000) ≤ Real.cos (5489/1024) ∧ Real.cos (5489/1024) ≤ (1207126391/2000000000)) ∧ ((-7973151631/10000000000) ≤ Real.sin (5489/1024) ∧ Real.sin (5489/1024) ≤ (-797315163/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((8579395543/10000000000) ≤ Real.cos (1105/2048) ∧ Real.cos (1105/2048) ≤ (1072424443/1250000000)) ∧ ((5137506409/10000000000) ≤ Real.sin (1105/2048) ∧ Real.sin (1105/2048) ≤ (513750641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-2873972767/10000000000) ≤ Real.cos (1907/1024) ∧ Real.cos (1907/1024) ≤ (-1436986383/5000000000)) ∧ ((1915622933/2000000000) ≤ Real.sin (1907/1024) ∧ Real.sin (1907/1024) ≤ (4789057333/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-9974257511/10000000000) ≤ Real.cos (6287/2048) ∧ Real.cos (6287/2048) ≤ (-997425751/1000000000)) ∧ ((717068409/10000000000) ≤ Real.sin (6287/2048) ∧ Real.sin (6287/2048) ≤ (71706841/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-2535104299/5000000000) ≤ Real.cos (4281/1024) ∧ Real.cos (4281/1024) ≤ (-5070208597/10000000000)) ∧ ((-8619337839/10000000000) ≤ Real.sin (4281/1024) ∧ Real.sin (4281/1024) ≤ (-4309668919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((2382174717/5000000000) ≤ Real.cos (2667/512) ∧ Real.cos (2667/512) ≤ (952869887/2000000000)) ∧ ((-4396048637/5000000000) ≤ Real.sin (2667/512) ∧ Real.sin (2667/512) ≤ (-8792097273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((9932004449/10000000000) ≤ Real.cos (12629/2048) ∧ Real.cos (12629/2048) ≤ (198640089/200000000)) ∧ ((-291042051/2500000000) ≤ Real.sin (12629/2048) ∧ Real.sin (12629/2048) ≤ (-1164168203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((7117509247/10000000000) ≤ Real.cos (1595/2048) ∧ Real.cos (1595/2048) ≤ (55605541/78125000)) ∧ ((3512159667/5000000000) ≤ Real.sin (1595/2048) ∧ Real.sin (1595/2048) ≤ (1404863867/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-497885489/10000000000) ≤ Real.cos (3319/2048) ∧ Real.cos (3319/2048) ≤ (-31117843/625000000)) ∧ ((9987597811/10000000000) ≤ Real.sin (3319/2048) ∧ Real.sin (3319/2048) ≤ (2496899453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (73/128) 73 128 (416763/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 72 128 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-981549729/1000000000) ≤ Real.cos (1707/512) ∧ Real.cos (1707/512) ≤ (-9815497289/10000000000)) ∧ ((-478017583/2500000000) ≤ Real.sin (1707/512) ∧ Real.sin (1707/512) ≤ (-1912070331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-1787791229/2000000000) ≤ Real.cos (2741/1024) ∧ Real.cos (2741/1024) ≤ (-558684759/625000000)) ∧ ((4482751727/10000000000) ≤ Real.sin (2741/1024) ∧ Real.sin (2741/1024) ≤ (280171983/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((289652009/312500000) ≤ Real.cos (197/512) ∧ Real.cos (197/512) ≤ (9268864289/10000000000)) ∧ ((93835477/250000000) ≤ Real.sin (197/512) ∧ Real.sin (197/512) ≤ (3753419081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-942966447/1000000000) ≤ Real.cos (7129/2048) ∧ Real.cos (7129/2048) ≤ (-9429664469/10000000000)) ∧ ((-3328877889/10000000000) ≤ Real.sin (7129/2048) ∧ Real.sin (7129/2048) ≤ (-52013717/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((4815581819/5000000000) ≤ Real.cos (6155/1024) ∧ Real.cos (6155/1024) ≤ (9631163639/10000000000)) ∧ ((-134542623/500000000) ≤ Real.sin (6155/1024) ∧ Real.sin (6155/1024) ≤ (-2690852459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-363920657/1250000000) ≤ Real.cos (1911/1024) ∧ Real.cos (1911/1024) ≤ (-582273051/2000000000)) ∧ ((4783407581/5000000000) ≤ Real.sin (1911/1024) ∧ Real.sin (1911/1024) ≤ (9566815163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((-8377505829/10000000000) ≤ Real.cos (7617/2048) ∧ Real.cos (7617/2048) ≤ (-2094376457/2500000000)) ∧ ((-5460530753/10000000000) ≤ Real.sin (7617/2048) ∧ Real.sin (7617/2048) ≤ (-85320793/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((5977073481/10000000000) ≤ Real.cos (10963/2048) ∧ Real.cos (10963/2048) ≤ (2988536741/5000000000)) ∧ ((-2004285917/2500000000) ≤ Real.sin (10963/2048) ∧ Real.sin (10963/2048) ≤ (-8017143667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 74 128 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 73 128 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((4309635041/5000000000) ≤ Real.cos (1089/2048) ∧ Real.cos (1089/2048) ≤ (8619270083/10000000000)) ∧ ((253516189/500000000) ≤ Real.sin (1089/2048) ∧ Real.sin (1089/2048) ≤ (5070323781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 74 128 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 73 128 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-2799056801/10000000000) ≤ Real.cos (1899/1024) ∧ Real.cos (1899/1024) ≤ (-3498821/12500000)) ∧ ((9600275049/10000000000) ≤ Real.sin (1899/1024) ∧ Real.sin (1899/1024) ≤ (192005501/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 74 128 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 73 128 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 74 128 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 73 128 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((-5141580339/10000000000) ≤ Real.cos (8545/2048) ∧ Real.cos (8545/2048) ≤ (-2570790169/5000000000)) ∧ ((-8576954683/10000000000) ≤ Real.sin (8545/2048) ∧ Real.sin (8545/2048) ≤ (-4288477341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 74 128 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 73 128 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((4686892121/10000000000) ≤ Real.cos (5325/1024) ∧ Real.cos (5325/1024) ≤ (2343446061/5000000000)) ∧ ((-4416815659/5000000000) ≤ Real.sin (5325/1024) ∧ Real.sin (5325/1024) ≤ (-8833631317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp199 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 74 128 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 73 128 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((396855561/400000000) ≤ Real.cos (12611/2048) ∧ Real.cos (12611/2048) ≤ (4960694513/5000000000)) ∧ ((-1251415123/10000000000) ≤ Real.sin (12611/2048) ∧ Real.sin (12611/2048) ≤ (-625707561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp202 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 74 128 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 73 128 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt204 : ((717897073/1000000000) ≤ Real.cos (1577/2048) ∧ Real.cos (1577/2048) ≤ (7178970731/10000000000)) ∧ ((6961492601/10000000000) ≤ Real.sin (1577/2048) ∧ Real.sin (1577/2048) ≤ (3480746301/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp205 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 74 128 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 73 128 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt207 : ((-400328163/10000000000) ≤ Real.cos (3299/2048) ∧ Real.cos (3299/2048) ≤ (-200164081/5000000000)) ∧ ((1998396731/2000000000) ≤ Real.sin (3299/2048) ∧ Real.sin (3299/2048) ≤ (1248997957/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp208 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 74 128 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((17:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3334109/16777216) :=
  rpow_hi 17 (by norm_num) (73/128) 73 128 (3334109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt210 : ((-3701446401/5000000000) ≤ Real.cos (1231/512) ∧ Real.cos (1231/512) ≤ (-7402892801/10000000000)) ∧ ((6722884661/10000000000) ≤ Real.sin (1231/512) ∧ Real.sin (1231/512) ≤ (3361442331/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp211 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 74 128 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((18:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (403397/2097152) :=
  rpow_hi 18 (by norm_num) (73/128) 73 128 (403397/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt213 : ((-399967721/400000000) ≤ Real.cos (1615/512) ∧ Real.cos (1615/512) ≤ (-156237391/156250000)) ∧ ((-127038797/10000000000) ≤ Real.sin (1615/512) ∧ Real.sin (1615/512) ≤ (-31759699/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp214 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 74 128 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((19:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (97787/524288) :=
  rpow_hi 19 (by norm_num) (73/128) 73 128 (97787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt216 : ((-7490760647/10000000000) ≤ Real.cos (7917/2048) ∧ Real.cos (7917/2048) ≤ (-3745380323/5000000000)) ∧ ((-6624839993/10000000000) ≤ Real.sin (7917/2048) ∧ Real.sin (7917/2048) ≤ (-828104999/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp217 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (37/64) 74 128 (742167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((20:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3038971/16777216) :=
  rpow_hi 20 (by norm_num) (73/128) 73 128 (3038971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt219 : ((-843054543/5000000000) ≤ Real.cos (1163/256) ∧ Real.cos (1163/256) ≤ (-337221817/2000000000)) ∧ ((-9856826881/10000000000) ≤ Real.sin (1163/256) ∧ Real.sin (1163/256) ≤ (-3850323/3906250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp220 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (37/64) 74 128 (2886101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((21:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (369447/2097152) :=
  rpow_hi 21 (by norm_num) (73/128) 73 128 (369447/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt222 : ((4583053553/10000000000) ≤ Real.cos (5313/1024) ∧ Real.cos (5313/1024) ≤ (2291526777/5000000000)) ∧ ((-8887948027/10000000000) ≤ Real.sin (5313/1024) ∧ Real.sin (5313/1024) ≤ (-4443974013/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp223 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (37/64) 74 128 (2809515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((22:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2878193/16777216) :=
  rpow_hi 22 (by norm_num) (73/128) 73 128 (2878193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt225 : ((1775824649/2000000000) ≤ Real.cos (11889/2048) ∧ Real.cos (11889/2048) ≤ (4439561623/5000000000)) ∧ ((-287507951/625000000) ≤ Real.sin (11889/2048) ∧ Real.sin (11889/2048) ≤ (-920025443/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp226 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (37/64) 74 128 (1369117/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((23:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (21923/131072) :=
  rpow_hi 23 (by norm_num) (73/128) 73 128 (21923/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt228 : ((9937004537/10000000000) ≤ Real.cos (115/1024) ∧ Real.cos (115/1024) ≤ (4968502269/5000000000)) ∧ ((560343827/5000000000) ≤ Real.sin (115/1024) ∧ Real.sin (115/1024) ≤ (224137531/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp229 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (37/64) 74 128 (2671683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((24:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (684713/4194304) :=
  rpow_hi 24 (by norm_num) (73/128) 73 128 (684713/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt231 : ((-9802197261/10000000000) ≤ Real.cos (3421/1024) ∧ Real.cos (3421/1024) ≤ (-490109863/500000000)) ∧ ((-98956163/500000000) ≤ Real.sin (3421/1024) ∧ Real.sin (3421/1024) ≤ (-1979123259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-898659403/1000000000) ≤ Real.cos (43/16) ∧ Real.cos (43/16) ≤ (-8986594029/10000000000)) ∧ ((438647099/1000000000) ≤ Real.sin (43/16) ∧ Real.sin (43/16) ≤ (4386470991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((1843336671/2000000000) ≤ Real.cos (51/128) ∧ Real.cos (51/128) ≤ (2304170839/2500000000)) ∧ ((3879787097/10000000000) ≤ Real.sin (51/128) ∧ Real.sin (51/128) ≤ (1939893549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-9374803523/10000000000) ≤ Real.cos (3581/1024) ∧ Real.cos (3581/1024) ≤ (-4687401761/5000000000)) ∧ ((-435047751/1250000000) ≤ Real.sin (3581/1024) ∧ Real.sin (3581/1024) ≤ (-3480382007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((9676973413/10000000000) ≤ Real.cos (6173/1024) ∧ Real.cos (6173/1024) ≤ (4838486707/5000000000)) ∧ ((-2521147667/10000000000) ≤ Real.sin (6173/1024) ∧ Real.sin (6173/1024) ≤ (-1260573833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-4131884267/5000000000) ≤ Real.cos (7659/2048) ∧ Real.cos (7659/2048) ≤ (-8263768533/10000000000)) ∧ ((-5631174801/10000000000) ≤ Real.sin (7659/2048) ∧ Real.sin (7659/2048) ≤ (-14077937/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((6151774449/10000000000) ≤ Real.cos (43/8) ∧ Real.cos (43/8) ≤ (123035489/200000000)) ∧ ((-1970971701/2500000000) ≤ Real.sin (43/8) ∧ Real.sin (43/8) ≤ (-7883886803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((1700130137/2000000000) ≤ Real.cos (71/128) ∧ Real.cos (71/128) ≤ (4250325343/5000000000)) ∧ ((1053355361/2000000000) ≤ Real.sin (71/128) ∧ Real.sin (71/128) ≤ (2633388403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-30232739/100000000) ≤ Real.cos (1923/1024) ∧ Real.cos (1923/1024) ≤ (-3023273899/10000000000)) ∧ ((595752593/625000000) ≤ Real.sin (1923/1024) ∧ Real.sin (1923/1024) ≤ (9532041489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-9984516517/10000000000) ≤ Real.cos (395/128) ∧ Real.cos (395/128) ≤ (-2496129129/2500000000)) ∧ ((556264261/10000000000) ≤ Real.sin (395/128) ∧ Real.sin (395/128) ≤ (278132131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-2463211003/5000000000) ≤ Real.cos (2149/512) ∧ Real.cos (2149/512) ≤ (-985284401/2000000000)) ∧ ((-8702319589/10000000000) ≤ Real.sin (2149/512) ∧ Real.sin (2149/512) ≤ (-2175579897/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((491815401/1000000000) ≤ Real.cos (669/128) ∧ Real.cos (669/128) ≤ (4918154011/10000000000)) ∧ ((-1741398991/2000000000) ≤ Real.sin (669/128) ∧ Real.sin (669/128) ≤ (-4353497477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((9951414807/10000000000) ≤ Real.cos (6333/1024) ∧ Real.cos (6333/1024) ≤ (1243926851/1250000000)) ∧ ((-984552353/10000000000) ≤ Real.sin (6333/1024) ∧ Real.sin (6333/1024) ≤ (-30767261/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-683105909/10000000000) ≤ Real.cos (3357/2048) ∧ Real.cos (3357/2048) ≤ (-170776477/2500000000)) ∧ ((9976641033/10000000000) ≤ Real.sin (3357/2048) ∧ Real.sin (3357/2048) ≤ (4988320517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-244810419/250000000) ≤ Real.cos (1713/512) ∧ Real.cos (1713/512) ≤ (-9792416759/10000000000)) ∧ ((-253370221/1250000000) ≤ Real.sin (1713/512) ∧ Real.sin (1713/512) ≤ (-2026961767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((1793026/1953125) ≤ Real.cos (835/2048) ∧ Real.cos (835/2048) ≤ (9180293121/10000000000)) ∧ ((1982562623/5000000000) ≤ Real.sin (835/2048) ∧ Real.sin (835/2048) ≤ (3965125247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-2334655949/2500000000) ≤ Real.cos (7183/2048) ∧ Real.cos (7183/2048) ≤ (-1867724759/2000000000)) ∧ ((-3576325713/10000000000) ≤ Real.sin (7183/2048) ∧ Real.sin (7183/2048) ≤ (-223520357/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((4852926489/5000000000) ≤ Real.cos (6185/1024) ∧ Real.cos (6185/1024) ≤ (9705852979/10000000000)) ∧ ((-2407575119/10000000000) ≤ Real.sin (6185/1024) ∧ Real.sin (6185/1024) ≤ (-1203787559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-321810579/1000000000) ≤ Real.cos (243/128) ∧ Real.cos (243/128) ≤ (-3218105789/10000000000)) ∧ ((4734020361/5000000000) ≤ Real.sin (243/128) ∧ Real.sin (243/128) ≤ (9468040723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-4093004947/5000000000) ≤ Real.cos (7687/2048) ∧ Real.cos (7687/2048) ≤ (-8186009893/10000000000)) ∧ ((-5743626209/10000000000) ≤ Real.sin (7687/2048) ∧ Real.sin (7687/2048) ≤ (-179488319/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((313329847/500000000) ≤ Real.cos (5519/1024) ∧ Real.cos (5519/1024) ≤ (6266596941/10000000000)) ∧ ((-7792930309/10000000000) ≤ Real.sin (5519/1024) ∧ Real.sin (5519/1024) ≤ (-1948232577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((8419958193/10000000000) ≤ Real.cos (1167/2048) ∧ Real.cos (1167/2048) ≤ (4209979097/5000000000)) ∧ ((5394840499/10000000000) ≤ Real.sin (1167/2048) ∧ Real.sin (1167/2048) ≤ (10789681/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-3176467249/10000000000) ≤ Real.cos (3879/2048) ∧ Real.cos (3879/2048) ≤ (-198529203/625000000)) ∧ ((237052283/250000000) ≤ Real.sin (3879/2048) ∧ Real.sin (3879/2048) ≤ (9482091321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-1998475011/2000000000) ≤ Real.cos (3177/1024) ∧ Real.cos (3177/1024) ≤ (-4996187527/5000000000)) ∧ ((78087329/2000000000) ≤ Real.sin (3177/1024) ∧ Real.sin (3177/1024) ≤ (195218323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-4776988569/10000000000) ≤ Real.cos (8631/2048) ∧ Real.cos (8631/2048) ≤ (-597123571/1250000000)) ∧ ((-2196309123/2500000000) ≤ Real.sin (8631/2048) ∧ Real.sin (8631/2048) ≤ (-8785236491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((5066229763/10000000000) ≤ Real.cos (10739/2048) ∧ Real.cos (10739/2048) ≤ (1266557441/2500000000)) ∧ ((-8621677099/10000000000) ≤ Real.sin (10739/2048) ∧ Real.sin (10739/2048) ≤ (-4310838549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((9967183093/10000000000) ≤ Real.cos (6351/1024) ∧ Real.cos (6351/1024) ≤ (4983591547/5000000000)) ∧ ((-809482043/10000000000) ≤ Real.sin (6351/1024) ∧ Real.sin (6351/1024) ≤ (-404741021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((1371111271/2000000000) ≤ Real.cos (835/1024) ∧ Real.cos (835/1024) ≤ (1713889089/2500000000)) ∧ ((1820050601/2500000000) ≤ Real.sin (835/1024) ∧ Real.sin (835/1024) ≤ (1456040481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-868091159/10000000000) ≤ Real.cos (3395/2048) ∧ Real.cos (3395/2048) ≤ (-434045579/5000000000)) ∧ ((311320301/312500000) ≤ Real.sin (3395/2048) ∧ Real.sin (3395/2048) ≤ (9962249633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-1928222453/2500000000) ≤ Real.cos (5021/2048) ∧ Real.cos (5021/2048) ≤ (-7712889811/10000000000)) ∧ ((1591212799/2500000000) ≤ Real.sin (5021/2048) ∧ Real.sin (5021/2048) ≤ (6364851197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp264 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (73/128) 73 128 (3227171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 72 128 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-660227977/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-819460363/1250000000) := imul_px (-660227977/1000000000) (-819460363/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1192800511/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-224929817/2000000000) := imul_px (-1192800511/10000000000) (-224929817/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (339772023/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (430539637/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1192800511/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-224929817/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-585434441/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2303164581/5000000000) := imul_px (-585434441/1250000000) (-2303164581/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (491418587/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2547600883/10000000000) := imul_nn (491418587/2000000000) (2547600883/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-642877649/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-581006033/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (158036553/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (711475899/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4157771167/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1057991567/2500000000) := imul_nn (4157771167/10000000000) (1057991567/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1474969581/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (785132347/5000000000) := imul_nn (1474969581/10000000000) (785132347/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2872015869/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1534977101/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (547852401/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (748304123/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3783559321/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-927919797/2500000000) := imul_px (-3783559321/10000000000) (-927919797/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1194072329/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-219873527/2000000000) := imul_px (-1194072329/10000000000) (-219873527/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-227885863/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-320862493/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (386297419/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1893848857/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (206820471/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3382485581/10000000000) := imul_nn (206820471/625000000) (3382485581/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-14447191/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-212162277/2000000000) := imul_px (-14447191/125000000) (-212162277/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (599396021/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (548152119/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (97353599/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (26032421/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-412666409/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-183237817/2500000000) := imul_px (-412666409/5000000000) (-183237817/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3092575561/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (6172683/19531250) := imul_nn (3092575561/10000000000) (6172683/19531250) hp7 hs7 (by norm_num)
  have hS7 : (786125633/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2007809327/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3481989957/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (124795349/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2625173503/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2541827481/10000000000) := imul_px (-2625173503/10000000000) (-2541827481/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1535759823/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1440024879/10000000000) := imul_px (-1535759823/10000000000) (-1440024879/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1052922237/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-267009077/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (973115067/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2553426289/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (742774323/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (157995791/1000000000) := imul_nn (742774323/5000000000) (157995791/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2366353311/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2281410379/10000000000) := imul_px (-2366353311/10000000000) (-2281410379/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (432626409/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (261484939/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-420123177/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27201591/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (286705127/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1186009607/5000000000) := imul_nn (286705127/1250000000) (1186009607/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (71406341/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (246992917/2000000000) := imul_nn (71406341/625000000) (246992917/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (109050697/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (341795897/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (722378279/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (301396099/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-292400199/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-497945123/10000000000) := imul_px (-292400199/5000000000) (-497945123/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1192786049/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (489662407/2000000000) := imul_nn (1192786049/5000000000) (489662407/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2141467027/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2920013847/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3107950377/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (395529253/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-471586083/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-575289661/2500000000) := imul_px (-471586083/2000000000) (-575289661/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (60012227/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (191691889/5000000000) := imul_nn (60012227/2000000000) (191691889/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-54115847/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (618855203/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (426001439/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1084669077/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-663968263/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-77476731/625000000) := imul_px (-663968263/5000000000) (-77476731/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-235644601/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1804506917/10000000000) := imul_px (-235644601/1250000000) (-1804506917/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-772199957/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-620772493/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (95178419/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2534169391/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (33259607/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (459235509/5000000000) := imul_nn (33259607/400000000) (459235509/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2002488681/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1931035287/10000000000) := imul_px (-2002488681/10000000000) (-1931035287/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-712909739/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (11907941/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-479633977/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (75391763/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1998864533/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2056709819/10000000000) := imul_nn (1998864533/10000000000) (2056709819/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-222775671/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-363625891/10000000000) := imul_px (-222775671/5000000000) (-363625891/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (642977397/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (294301043/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-925185319/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (239508213/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (46482319/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1567507633/10000000000) := imul_nn (46482319/312500000) (1567507633/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (154549463/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (330035893/2500000000) := imul_nn (154549463/1250000000) (330035893/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1386694501/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3921915977/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (62242077/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (311930357/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (30006653/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (26009797/2500000000) := imul_nn (30006653/10000000000) (26009797/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (118656263/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1943883697/10000000000) := imul_nn (118656263/625000000) (1943883697/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (560679131/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (805191033/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2209710593/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1751767741/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-424612459/2500000000) (-1160781013/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (1529318259/500000000) (1941656627/400000000) hT hI17 (by norm_num)
  have e3 := icmul (510113101/10000000000) (442166549/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (5879605689/2000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (24574650429/5000000000) := iadd (5879605689/2000000000) (24574650429/5000000000) (iadd (1805494709/625000000) (23690317331/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (606313019/156250000) (2788976509/500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-92378377/625000000) (-228739573/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (2017156471/625000000) (33046022849/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (6672968659/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (6245770169/2500000000) := isub (6672968659/10000000000) (6245770169/2500000000) (isub (9929747877/2500000000) (14314396053/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-43891533/10000000000) (-12424629/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (13139327123/5000000000) (210409927/78125000) hT hi17 (by norm_num)
  have hY := iadd (26234762713/10000000000) (26920046027/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (83069199/2000000000) (720730459/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-164015187/2000000000) (-393048871/5000000000) hM hi17 (by norm_num)
  have hYI := isub (1201443737/10000000000) (2261536853/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-480519190431/2500000000) (-383669441223/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21627807617/10000000000) (23813247681/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-19997130557/10000000000) (-2878158947/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (164241589/400000000) (2314509197/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-993193177/625000000) (-2254599/20000000) g1 g2 (by norm_num)
  have g3 := imul_nn (64897811/10000000000) (30968887/1250000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-7472587363/200000000) (-182099128491/5000000000) hw hi17 (by norm_num)
  have hZI := isub (364263154793/10000000000) (186938559623/5000000000) g3 g4 (by norm_num)
  have hPR2 : (7930053963/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (1441055741/400000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7327803931/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (5243017957/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7930053963/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7327803931/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (37/64) (75/128) (28375/2048) (3261121/16777216) (7930053963/5000000000) (7327803931/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6566623887/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1304055641/2000000000) := imul_px (-6566623887/10000000000) (-1304055641/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-593179371/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1118575291/10000000000) := imul_px (-593179371/5000000000) (-1118575291/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3433376113/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (695944359/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-593179371/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1118575291/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1160862489/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4566962731/10000000000) := imul_px (-1160862489/2500000000) (-4566962731/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (152255889/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (505165753/2000000000) := imul_nn (152255889/625000000) (505165753/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1210073843/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-135905117/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (624867741/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (703626737/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4112983841/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2093189723/5000000000) := imul_nn (4112983841/10000000000) (2093189723/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (729540637/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (388337443/2500000000) := imul_nn (729540637/5000000000) (388337443/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1451454999/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (309913851/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (677204189/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1480301623/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3736283243/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1832650891/5000000000) := imul_px (-3736283243/10000000000) (-1832650891/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-294788059/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1085631043/10000000000) := imul_px (-294788059/2500000000) (-1085631043/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-166674649/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-70770409/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (38241613/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1874972203/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (326312903/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3335467159/10000000000) := imul_nn (326312903/1000000000) (3335467159/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-284927341/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1046065583/10000000000) := imul_px (-284927341/2500000000) (-1046065583/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (485951157/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2769303887/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (97488789/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (41445331/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-812880579/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-36094649/500000000) := imul_px (-812880579/10000000000) (-36094649/500000000) hp7 hc7 (by norm_num)
  have hi7 : (3045916809/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3112730839/10000000000) := imul_nn (3045916809/10000000000) (3112730839/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (808437603/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2047410907/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (687174393/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3941637459/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-258287053/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2500867369/10000000000) := imul_px (-258287053/1000000000) (-2500867369/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1511012047/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1416819693/10000000000) := imul_px (-1511012047/10000000000) (-1416819693/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-241498831/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-226728231/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (962429959/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1262408883/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (146026551/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1553068141/10000000000) := imul_nn (146026551/1000000000) (1553068141/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2326079647/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-28032277/125000000) := imul_px (-2326079647/10000000000) (-28032277/125000000) hp9 hs9 (by norm_num)
  have hS9 : (247135093/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1099611679/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-401219729/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (141117803/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2252749523/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (116486539/500000000) := imul_nn (2252749523/10000000000) (116486539/500000000) hp10 hc10 (by norm_num)
  have hi10 : (112213271/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (303236899/2500000000) := imul_nn (112213271/1000000000) (303236899/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2747019709/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3429342459/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (720912981/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (747591601/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-573947087/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-97740733/2000000000) := imul_px (-573947087/10000000000) (-97740733/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2341297811/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2402873811/10000000000) := imul_nn (2341297811/10000000000) (2402873811/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1086536311/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1470319397/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (382776349/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3898057013/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-289074567/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2256916589/10000000000) := imul_px (-289074567/1250000000) (-2256916589/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (294292163/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (376012791/10000000000) := imul_nn (294292163/10000000000) (376012791/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-69761957/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (136744441/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (671300591/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1068517451/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-32539783/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1215034471/10000000000) := imul_px (-32539783/250000000) (-1215034471/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-923878397/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-884353469/5000000000) := imul_px (-923878397/5000000000) (-884353469/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-720557617/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-265656133/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1508746161/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1252681433/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (407261159/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (449864021/5000000000) := imul_nn (407261159/5000000000) (449864021/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-980812233/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1891629491/10000000000) := imul_px (-980812233/5000000000) (-1891629491/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-156648229/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (11512993/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-90575661/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4909867/80000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp74 rp75 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (978509803/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (503413417/2500000000) := imul_nn (978509803/5000000000) (503413417/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-109055989/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-356013619/10000000000) := imul_px (-109055989/2500000000) (-356013619/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (133042669/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (595517361/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-889102261/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (64429939/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp76 rp77 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (363890369/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1533919039/10000000000) := imul_nn (363890369/2500000000) (1533919039/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (75618889/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1291855501/10000000000) := imul_nn (75618889/625000000) (1291855501/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1392994083/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3915988483/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (320799963/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1549575257/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-810731991/5000000000) (-282951923/2500000000) hM hS16 (by norm_num)
  have e2 := imul_nn (177617917/400000000) (21469334921/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (363890369/156250000) (1533919039/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (26107967559/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (44880231853/10000000000) := iadd (26107967559/10000000000) (44880231853/10000000000) (iadd (2818983943/10000000000) (20337527229/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38563082289/10000000000) (13563985987/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-128324201/2000000000) (-16290623/1250000000) hM hI16 (by norm_num)
  have f3 := icmul (75618889/39062500) (1291855501/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (18023719257/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (35539129369/10000000000) := isub (18023719257/10000000000) (35539129369/10000000000) (isub (38693407273/10000000000) (54897564953/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-635138353/10000000000) (-591321849/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (16747220823/10000000000) (3579726547/2000000000) hT hi16 (by norm_num)
  have hY := iadd (1611208247/1000000000) (8653655443/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20147586289/10000000000) (10626209163/5000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-534908919/10000000000) (-245761389/5000000000) hM hi16 (by norm_num)
  have hYI := isub (20639109067/10000000000) (4357465449/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1922063333989/10000000000) (-95916688919/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (11895294189/5000000000) (25978088379/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-294828954217/10000000000) (-279225274591/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1439214289/5000000000) (1677996819/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-291950525639/10000000000) (-275869280953/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3462866393/10000000000) (3984828437/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-248302809129/10000000000) (-232099630483/10000000000) hw hi16 (by norm_num)
  have hZI := isub (58890624219/2500000000) (126143818783/5000000000) g3 g4 (by norm_num)
  have hPR2 : (15933736461/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (35387371447/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4178471819/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (26533572949/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15933736461/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4178471819/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (75/128) (19/32) (28375/2048) (1652537/8388608) (15933736461/10000000000) (4178471819/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6592192347/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-409055937/625000000) := imul_px (-6592192347/10000000000) (-409055937/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-1251257121/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1181749703/10000000000) := imul_px (-1251257121/10000000000) (-1181749703/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3407807653/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (215944063/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1251257121/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1181749703/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt79.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-188754893/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-928647509/2000000000) := imul_px (-188754893/400000000) (-928647509/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2389586299/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2478495303/10000000000) := imul_nn (2389586299/10000000000) (2478495303/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-40970771/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1188132537/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (569164589/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (405233/3125000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4128576857/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4203236531/10000000000) := imul_nn (4128576857/10000000000) (4203236531/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1553253177/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (823552427/5000000000) := imul_nn (1553253177/10000000000) (823552427/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (563502437/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1507551997/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (538316471/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1471925227/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3758874421/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-737076917/2000000000) := imul_px (-3758874421/10000000000) (-737076917/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1274868851/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1179056223/10000000000) := imul_px (-1274868851/10000000000) (-1179056223/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-235340559/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-670280591/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (44272297/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1764794231/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3334729843/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (212935073/625000000) := imul_nn (3334729843/10000000000) (212935073/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-1077436483/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-39269447/400000000) := imul_px (-1077436483/10000000000) (-39269447/400000000) hp6 hs6 (by norm_num)
  have hS6 : (2393367607/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2736680577/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (339277021/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (97882257/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-906775203/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-812787027/10000000000) := imul_px (-906775203/10000000000) (-812787027/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3070375623/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3140225389/10000000000) := imul_nn (3070375623/10000000000) (3140225389/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (371648101/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (38477871/200000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (852413161/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (784656689/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-516856987/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2499456599/10000000000) := imul_px (-516856987/2000000000) (-2499456599/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-40150213/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-301982903/2000000000) := imul_px (-40150213/250000000) (-301982903/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1097692531/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-575563049/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (450911031/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (241336893/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (388039399/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1645930203/10000000000) := imul_nn (388039399/2500000000) (1645930203/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1160836039/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2235896503/10000000000) := imul_px (-1160836039/5000000000) (-2235896503/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (90893013/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (535183577/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-259013977/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (177472427/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (112791603/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2335765449/10000000000) := imul_nn (112791603/500000000) (2335765449/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (606201323/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (52207167/400000000) := imul_nn (606201323/5000000000) (52207167/400000000) hp10 hs10 (by norm_num)
  have hS10 : (21682377/80000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3406132603/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (173593673/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (741325801/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-330866947/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-573850799/10000000000) := imul_px (-330866947/5000000000) (-573850799/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2366136893/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2430998747/10000000000) := imul_nn (2366136893/10000000000) (2430998747/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2048563231/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (708070451/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (612102317/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3913650349/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt88.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2366665373/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-289029787/1250000000) := imul_px (-2366665373/10000000000) (-289029787/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (224372187/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (306318133/10000000000) := imul_nn (224372187/10000000000) (306318133/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-159051071/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (130010877/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (821220943/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2109984241/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt89.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt89.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt89.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt89.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1265389481/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1176462607/10000000000) := imul_px (-1265389481/10000000000) (-1176462607/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1926844701/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-369434123/2000000000) := imul_px (-1926844701/10000000000) (-369434123/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1583491623/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-656419099/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1358039071/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2372797867/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (179817989/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (493068201/5000000000) := imul_nn (179817989/2000000000) (493068201/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-6161881/31250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-949376541/5000000000) := imul_px (-6161881/31250000) (-949376541/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-342200839/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (329717303/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-613762849/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (94808957/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt91.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (503289769/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (82744889/400000000) := imul_nn (503289769/2500000000) (82744889/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-74476329/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-291762047/10000000000) := imul_px (-74476329/2000000000) (-291762047/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (664378699/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (299792441/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-493072247/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (91141369/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (314688819974108567/8192000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (187445/262144) (197067/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (751/1024) (4811/262144) (by norm_num) hx16
  have hc16r : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1887972313/2500000000) := cos_encl2 _ (751/1024) (isub (3652467709/5000000000) (1887972313/2500000000) (imul_nn (3713893391/5000000000) (116078717/156250000) pt92.1 hd16.1 (by norm_num)) (imul_px (-30712841/2500000000) (30712841/2500000000) pt92.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6830323561/10000000000) := sin_encl2 _ (751/1024) (iadd (1280569/1953125) (6830323561/10000000000) (imul_nn (3346427381/5000000000) (6693982079/10000000000) pt92.2 hd16.1 (by norm_num)) (imul_px (-68170741/5000000000) (68170741/5000000000) pt92.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1887972313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6830323561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1439053749/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (4750881/31250000) := imul_nn (1439053749/10000000000) (4750881/31250000) hp16 hc16 (by norm_num)
  have hi16 : (645808243/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1375022471/10000000000) := imul_nn (645808243/5000000000) (1375022471/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2767811147/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (489827681/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (38183999/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1557305209/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (160784857275136913/4096000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1669817/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3223/2048) (19641/1048576) (by norm_num) hx17
  have hc17r : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (78987069/5000000000) := cos_encl2 _ (3223/2048) (isub (-43330349/2000000000) (78987069/5000000000) (imul_py (-14670689/5000000000) (-29336229/10000000000) pt93.1 hd17.1 (by norm_num)) (imul_px (-187310367/10000000000) (187310367/10000000000) pt93.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250063319/1250000000) := sin_encl2 _ (3223/2048) (iadd (999765309/1000000000) (1250063319/1250000000) (imul_nn (9998202687/10000000000) (1999991391/2000000000) pt93.2 hd17.1 (by norm_num)) (imul_nx (-549597/10000000000) (549597/10000000000) pt93.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (78987069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250063319/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-10528081/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (30706691/10000000000) := imul_px (-10528081/2500000000) (30706691/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1900778651/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1943878051/10000000000) := imul_nn (1900778651/10000000000) (1943878051/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2725698823/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3949328139/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2206250643/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (175059163/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp95 rp96 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (82014298630276981/2048000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615233/262144) (625343/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2423/1024) (5055/262144) (by norm_num) hx18
  have hc18r : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3502615113/5000000000) := cos_encl2 _ (2423/1024) (isub (-3638259891/5000000000) (-3502615113/5000000000) (imul_py (-1785384723/2500000000) (-1785052779/2500000000) pt94.1 hd18.1 (by norm_num)) (imul_px (-13498089/1000000000) (13498089/1000000000) pt94.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7137599703/10000000000) := sin_encl2 _ (2423/1024) (iadd (1372174693/2000000000) (7137599703/10000000000) (imul_nn (874823233/1250000000) (874985913/1250000000) pt94.2 hd18.1 (by norm_num)) (imul_nx (-137712399/10000000000) (137712399/10000000000) pt94.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3502615113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7137599703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-273684181/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1287984997/10000000000) := imul_px (-273684181/2000000000) (-1287984997/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1261443493/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (671147811/5000000000) := imul_nn (1261443493/10000000000) (671147811/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (678638959/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1330671571/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (433461767/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2421739441/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-1122754139/10000000000) (-561997887/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (1921793381/400000000) (67170159769/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-2463157629/1000000000) (-11591864973/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (696578253/312500000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (678506749/156250000) := iadd (696578253/312500000) (678506749/156250000) (iadd (23461040193/5000000000) (33304080941/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4701264761/2500000000) (922698583/250000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1021671327/5000000000) (-1435842103/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (11352991437/5000000000) (6040330299/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-3920420049/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (162453031/100000000) := isub (-3920420049/10000000000) (162453031/100000000) (isub (20240901147/10000000000) (19475642987/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (533306287/10000000000) (57730257/1000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (17477274957/10000000000) (18615175907/10000000000) hT hi18 (by norm_num)
  have hY := iadd (4502645311/2500000000) (19192478477/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9488742809/5000000000) (-17845006977/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-283140483/5000000000) (-261158223/5000000000) hM hi18 (by norm_num)
  have hYI := isub (-4613792293/2500000000) (-17278726011/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-962865834237/5000000000) (-960999318361/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10824203491/5000000000) (23835906983/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (49510108167/2000000000) (263521147257/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (682706053/2500000000) (3199483359/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (250281365047/10000000000) (33340078827/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3261755341/10000000000) (-139414117/500000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-129245059387/5000000000) (-30306158423/1250000000) hw hi18 (by norm_num)
  have hZI := isub (239187512043/10000000000) (127850918217/5000000000) g3 g4 (by norm_num)
  have hPR2 : (86581093/62500000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (35653959049/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1456573137/2500000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (5331338497/2000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (86581093/62500000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1456573137/2500000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (37/64) (75/128) (14201/1024) (197195/1048576) (86581093/62500000) (1456573137/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3278295471/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3254774277/5000000000) := imul_px (-3278295471/5000000000) (-3254774277/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-248899931/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-293841883/2500000000) := imul_px (-248899931/2000000000) (-293841883/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1721704529/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1745225723/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-248899931/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-293841883/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt79.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-584818031/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4603555689/10000000000) := imul_px (-584818031/1250000000) (-4603555689/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (236916451/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (245731377/1000000000) := imul_nn (236916451/1000000000) (245731377/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-123513519/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1113104243/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (224932971/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (640973119/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4084104011/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2078979593/5000000000) := imul_nn (4084104011/10000000000) (2078979593/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1536521603/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1629362209/10000000000) := imul_nn (1536521603/10000000000) (1629362209/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2848968821/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3044854943/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1330593229/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2911308447/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3711906783/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3639335729/10000000000) := imul_px (-3711906783/10000000000) (-3639335729/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-629469597/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1164323923/10000000000) := imul_px (-629469597/5000000000) (-1164323923/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-431468981/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-297240393/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (43820227/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (436746131/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3288375453/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1679801261/5000000000) := imul_nn (3288375453/10000000000) (1679801261/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1062459519/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-484044779/5000000000) := imul_px (-1062459519/10000000000) (-484044779/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2425437491/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (345640217/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (67957549/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (389447483/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-893094199/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-80052423/1000000000) := imul_px (-893094199/10000000000) (-80052423/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3024051809/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (773211781/2500000000) := imul_nn (3024051809/10000000000) (773211781/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (383085823/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (982298753/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1681919777/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (387174209/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-508528171/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2459179269/10000000000) := imul_px (-508528171/2000000000) (-2459179269/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-395032183/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-185697887/1250000000) := imul_px (-395032183/2500000000) (-185697887/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-1010297563/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-494581763/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (891855411/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1193079497/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1525740817/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (25279963/156250000) := imul_nn (1525740817/10000000000) (25279963/156250000) hp9 hc9 (by norm_num)
  have hi9 : (-2282158857/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2197842903/10000000000) := imul_px (-2282158857/10000000000) (-2197842903/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (257721627/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1123335869/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-99689607/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (188316091/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (276951829/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (573530837/2500000000) := imul_nn (276951829/1250000000) (573530837/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (148848461/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (640955199/5000000000) := imul_nn (148848461/1250000000) (640955199/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1365528943/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3417459217/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (692339653/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1470226489/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-324726387/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-563200593/10000000000) := imul_px (-324726387/5000000000) (-563200593/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (580555827/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (29823523/125000000) := imul_nn (580555827/2500000000) (29823523/125000000) hp11 hs11 (by norm_num)
  have hS11 : (260200639/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (44597791/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3014562961/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3856108329/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt88.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1160581777/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2267783223/10000000000) := imul_px (-1160581777/5000000000) (-2267783223/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (220058409/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (15021441/500000000) := imul_nn (220058409/10000000000) (15021441/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-119779221/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (586475401/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (323462137/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4156537149/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt89.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt89.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt89.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt89.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1240285159/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-576561263/5000000000) := imul_px (-1240285159/10000000000) (-576561263/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-59019301/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-905262111/5000000000) := imul_px (-59019301/312500000) (-905262111/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1479843601/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4533177/80000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (673001869/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2346012927/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (55046413/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (483006299/5000000000) := imul_nn (55046413/625000000) (483006299/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1931563921/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-372001211/2000000000) := imul_px (-1931563921/10000000000) (-372001211/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-599100993/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (399365473/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-585560183/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (60750859/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp74 rp75 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt91.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (985507451/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (405063339/2000000000) := imul_nn (985507451/5000000000) (405063339/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-364586029/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-285654199/10000000000) := imul_px (-364586029/10000000000) (-285654199/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1371913909/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (303085271/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-237536553/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (200352673/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp76 rp77 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (314688819974108567/8192000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (187445/262144) (197067/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (751/1024) (4811/262144) (by norm_num) hx16
  have hc16r : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1887972313/2500000000) := cos_encl2 _ (751/1024) (isub (3652467709/5000000000) (1887972313/2500000000) (imul_nn (3713893391/5000000000) (116078717/156250000) pt92.1 hd16.1 (by norm_num)) (imul_px (-30712841/2500000000) (30712841/2500000000) pt92.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6830323561/10000000000) := sin_encl2 _ (751/1024) (iadd (1280569/1953125) (6830323561/10000000000) (imul_nn (3346427381/5000000000) (6693982079/10000000000) pt92.2 hd16.1 (by norm_num)) (imul_px (-68170741/5000000000) (68170741/5000000000) pt92.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1887972313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6830323561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (704108857/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (4649079/31250000) := imul_nn (704108857/5000000000) (4649079/31250000) hp16 hc16 (by norm_num)
  have hi16 : (157992467/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (672779227/5000000000) := imul_nn (157992467/1250000000) (672779227/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2780131623/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (489048431/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (78448381/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1545911127/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp97 rp98 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (160784857275136913/4096000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1669817/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3223/2048) (19641/1048576) (by norm_num) hx17
  have hc17r : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (78987069/5000000000) := cos_encl2 _ (3223/2048) (isub (-43330349/2000000000) (78987069/5000000000) (imul_py (-14670689/5000000000) (-29336229/10000000000) pt93.1 hd17.1 (by norm_num)) (imul_px (-187310367/10000000000) (187310367/10000000000) pt93.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250063319/1250000000) := sin_encl2 _ (3223/2048) (iadd (999765309/1000000000) (1250063319/1250000000) (imul_nn (9998202687/10000000000) (1999991391/2000000000) pt93.2 hd17.1 (by norm_num)) (imul_nx (-549597/10000000000) (549597/10000000000) pt93.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (78987069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250063319/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-41190433/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (30034483/10000000000) := imul_px (-41190433/10000000000) (30034483/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1859168283/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1901324139/10000000000) := imul_nn (1859168283/10000000000) (1901324139/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (273894119/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3942421931/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2172961807/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1723617633/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1632409081/10000000000) (-556347429/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (6021268679/2000000000) (47806824231/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-700237361/10000000000) (510586211/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (27773696953/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (737573681/156250000) := iadd (27773696953/10000000000) (737573681/156250000) (iadd (14236967157/5000000000) (46694129373/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9486994173/2500000000) (54674154143/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1427370853/10000000000) (-441382867/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (31605860811/10000000000) (32322510363/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (6508232063/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (4899132837/2000000000) := isub (6508232063/10000000000) (4899132837/2000000000) (isub (19415371213/5000000000) (14025381249/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-6218077/5000000000) (8527707/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (25758740249/10000000000) (3295984387/1250000000) hT hi17 (by norm_num)
  have hY := iadd (5149260819/2000000000) (2638493051/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-571235683/10000000000) (208261569/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-787267027/10000000000) (-377643557/5000000000) hM hi17 (by norm_num)
  have hYI := isub (184051431/10000000000) (240758033/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1925718240739/10000000000) (-1921985208987/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (74416399/31250000) (13001403809/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-5783795177/10000000000) (3966058409/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (110682087/250000000) (4943976581/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-1356511697/10000000000) (12876093399/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-107106691/10000000000) (78098089/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-366141457603/10000000000) (-178664697047/5000000000) hw hi17 (by norm_num)
  have hZI := isub (357222287403/10000000000) (91554888923/2500000000) g3 g4 (by norm_num)
  have hPR2 : (1457458213/1000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (17197340821/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (119647291/156250000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (26198832371/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1457458213/1000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (119647291/156250000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (75/128) (19/32) (14201/1024) (3189731/16777216) (1457458213/1000000000) (119647291/156250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (56831/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (56831/4096) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp100 rp101 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19696123709226378527/2048000000000000000) := imul_nn (4921691555559278907/512000000000000000) (19696123709226378527/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (872683/262144) (874005/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (661/262144) (by norm_num) hx2
  have hc2r : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815344079/10000000000) := cos_encl2 _ (6823/2048) (isub (-9824897049/10000000000) (-9815344079/10000000000) (imul_py (-4910068087/5000000000) (-4910052477/5000000000) pt99.1 hd2.1 (by norm_num)) (imul_nx (-38087/80000000) (38087/80000000) pt99.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1863333417/10000000000) := sin_encl2 _ (6823/2048) (iadd (-1912862661/10000000000) (-1863333417/10000000000) (imul_py (-1888101041/10000000000) (-1888095037/10000000000) pt99.2 hd2.1 (by norm_num)) (imul_nx (-1238081/500000000) (1238081/500000000) pt99.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9815344079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1863333417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1330542377/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1652586749/2500000000) := imul_px (-1330542377/2000000000) (-1652586749/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1295252673/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-627450263/5000000000) := imul_px (-1295252673/10000000000) (-627450263/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (669457623/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (847413251/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1295252673/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-627450263/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62435234977347882169/4096000000000000000) := imul_nn (7800696555681297389/512000000000000000) (62435234977347882169/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2798747/1048576) (2806629/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (3941/1048576) (by norm_num) hx3
  have hc3r : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2226083753/2500000000) := cos_encl2 _ (2737/1024) (isub (-446917823/500000000) (-2226083753/2500000000) (imul_py (-4460688621/5000000000) (-892131423/1000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-8489609/5000000000) (8489609/5000000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4551165613/10000000000) := sin_encl2 _ (2737/1024) (iadd (89681459/200000000) (4551165613/10000000000) (imul_nn (4517603327/10000000000) (1129408809/2500000000) pt102.2 hd3.1 (by norm_num)) (imul_nx (-33530377/10000000000) (33530377/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2226083753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4551165613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-963622869/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4758753023/10000000000) := imul_px (-963622869/2000000000) (-4758753023/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2396427771/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2453251493/10000000000) := imul_nn (2396427771/10000000000) (2453251493/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-147082623/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1369100019/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (550587549/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1198350967/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939224741842752409/204800000000000000) := imul_nn (9843383111125161279/512000000000000000) (3939224741842752409/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (394053/1048576) (403643/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (779/2048) (4795/1048576) (by norm_num) hx4
  have hc4r : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9302246717/10000000000) := cos_encl2 _ (779/2048) (isub (9268194707/10000000000) (9302246717/10000000000) (imul_nn (928517217/1000000000) (4642634627/5000000000) pt105.1 hd4.1 (by norm_num)) (imul_px (-16977463/10000000000) (16977463/10000000000) pt105.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (375511097/1000000000) := sin_encl2 _ (779/2048) (iadd (3670151523/10000000000) (375511097/1000000000) (imul_nn (3712611837/10000000000) (116020333/312500000) pt105.2 hd4.1 (by norm_num)) (imul_px (-21230157/5000000000) (21230157/5000000000) pt105.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9302246717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (375511097/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4203709411/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2132550169/5000000000) := imul_nn (4203709411/10000000000) (2132550169/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (104040289/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (860863271/5000000000) := imul_nn (104040289/625000000) (860863271/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2732883181/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2896000319/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1382909861/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2920077509/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp109 rp110 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9146596600159291669/409600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (9146596600159291669/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (909683/262144) (912525/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3559/1024) (1421/262144) (by norm_num) hx5
  have hc5r : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714749643/5000000000) := cos_encl2 _ (3559/1024) (isub (-4732589039/5000000000) (-4714749643/5000000000) (imul_py (-9447408083/10000000000) (-9447269281/10000000000) pt108.1 hd5.1 (by norm_num)) (imul_nx (-3553999/2000000000) (3553999/2000000000) pt108.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1613461459/5000000000) := sin_encl2 _ (3559/1024) (iadd (-1664696963/5000000000) (-1613461459/5000000000) (imul_py (-409772813/1250000000) (-163906717/500000000) pt108.2 hd5.1 (by norm_num)) (imul_nx (-25605711/5000000000) (25605711/5000000000) pt108.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714749643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1613461459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3827879847/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3765799129/10000000000) := imul_px (-3827879847/10000000000) (-3765799129/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1346463829/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-161089459/1250000000) := imul_px (-1346463829/10000000000) (-161089459/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-547498333/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-86979881/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1419355893/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1631361837/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp112 rp113 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20365496479150034659/819200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (20365496479150034659/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (393931/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6149/1024) (395/65536) (by norm_num) hx6
  have hc6r : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9631789903/10000000000) := cos_encl2 _ (6149/1024) (isub (9598498821/10000000000) (9631789903/10000000000) (imul_nn (9615057037/10000000000) (9615231687/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_nx (-2069777/1250000000) (2069777/1250000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268923551/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1402595839/5000000000) (-268923551/1000000000) (imul_py (-549447709/2000000000) (-2747188643/10000000000) pt111.2 hd6.1 (by norm_num)) (imul_px (-57953133/10000000000) (57953133/10000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9631789903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-268923551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (690945481/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3515581017/10000000000) := imul_nn (690945481/2000000000) (3515581017/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1023888469/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-967919649/10000000000) := imul_px (-1023888469/10000000000) (-967919649/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2359730739/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2645782207/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (12358357/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (165860547/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27647004920253282381/1024000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (27647004920253282381/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (971733/524288) (978475/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3809/2048) (3371/524288) (by norm_num) hx7
  have hc7r : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2788892163/10000000000) := cos_encl2 _ (3809/2048) (isub (-116488369/400000000) (-2788892163/10000000000) (imul_py (-712645039/2500000000) (-178157577/625000000) pt114.1 hd7.1 (by norm_num)) (imul_px (-61629069/10000000000) (61629069/10000000000) pt114.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801715473/5000000000) := sin_encl2 _ (3809/2048) (iadd (9566576223/10000000000) (4801715473/5000000000) (imul_nn (239622613/250000000) (9585102649/10000000000) pt114.2 hd7.1 (by norm_num)) (imul_nx (-18328297/10000000000) (18328297/10000000000) pt114.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2788892163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4801715473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-974664493/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-459654527/5000000000) := imul_px (-974664493/10000000000) (-459654527/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3153452923/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (803524269/2500000000) := imul_nn (3153452923/10000000000) (803524269/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (692533123/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1726473153/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3548920347/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (60586551/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp118 rp119 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118176742255257396137/4096000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (118176742255257396137/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3884785/1048576) (3899663/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3801/1024) (7439/1048576) (by norm_num) hx8
  have hc8r : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2094690077/2500000000) := cos_encl2 _ (3801/1024) (isub (-8455577653/10000000000) (-2094690077/2500000000) (imul_py (-2104318723/2500000000) (-8417063069/10000000000) pt117.1 hd8.1 (by norm_num)) (imul_nx (-38302761/10000000000) (38302761/10000000000) pt117.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5339174911/10000000000) := sin_encl2 _ (3801/1024) (iadd (-682342691/1250000000) (-5339174911/10000000000) (imul_py (-2699513077/5000000000) (-1079778057/2000000000) pt117.2 hd8.1 (by norm_num)) (imul_nx (-29857687/5000000000) (29857687/5000000000) pt117.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2094690077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5339174911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-656289427/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-255938741/1000000000) := imul_px (-656289427/2500000000) (-255938741/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-847373059/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-40772789/250000000) := imul_px (-847373059/5000000000) (-40772789/250000000) hp8 hs8 (by norm_num)
  have hS8 : (-620045731/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-832914257/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1854174229/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (280828463/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124870469954645355241/4096000000000000000) := imul_nn (7800696555684592021/256000000000000000) (124870469954645355241/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399515/262144) (1403429/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10949/2048) (1957/262144) (by norm_num) hx9
  have hc9r : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (747785509/1250000000) := cos_encl2 _ (10949/2048) (isub (2930905013/5000000000) (747785509/1250000000) (imul_nn (740245567/1250000000) (2961064781/5000000000) pt120.1 hd9.1 (by norm_num)) (imul_nx (-6015451/1000000000) (6015451/1000000000) pt120.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8013379547/10000000000) := sin_encl2 _ (10949/2048) (iadd (-506376611/625000000) (-8013379547/10000000000) (imul_py (-8057814931/10000000000) (-1007198799/1250000000) pt120.2 hd9.1 (by norm_num)) (imul_px (-8842169/2000000000) (8842169/2000000000) pt120.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (747785509/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8013379547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1674229763/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (173822427/1000000000) := imul_nn (1674229763/10000000000) (173822427/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-588535151/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-572188389/2500000000) := imul_px (-588535151/2500000000) (-572188389/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (434138301/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (905310013/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3999731/80000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-10531463/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp124 rp125 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65429106709997660739/2048000000000000000) := imul_nn (3269901090559515511/102400000000000000) (65429106709997660739/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135449/262144) (139495/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (537/1024) (2023/262144) (by norm_num) hx10
  have hc10r : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (543425929/625000000) := cos_encl2 _ (537/1024) (isub (8617276831/10000000000) (543425929/625000000) (imul_nn (8655916969/10000000000) (4328087363/5000000000) pt123.1 hd10.1 (by norm_num)) (imul_px (-19320069/5000000000) (19320069/5000000000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536929889/5000000000) := sin_encl2 _ (537/1024) (iadd (988021797/2000000000) (2536929889/5000000000) (imul_nn (5006909833/10000000000) (500705893/1000000000) pt123.2 hd10.1 (by norm_num)) (imul_px (-4175053/625000000) (4175053/625000000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (543425929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2536929889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (11588501/50000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (238100633/1000000000) := imul_nn (11588501/50000000) (238100633/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (265738047/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1389436399/10000000000) := imul_nn (265738047/2000000000) (1389436399/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2751838501/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3286316343/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (41436193/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1347310547/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp127 rp128 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136274786248454915553/4096000000000000000) := imul_nn (17026255384498180117/512000000000000000) (136274786248454915553/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (963689/524288) (972183/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/2048) (4247/524288) (by norm_num) hx11
  have hc11r : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1320614817/5000000000) := cos_encl2 _ (3781/2048) (isub (-349653019/1250000000) (-1320614817/5000000000) (imul_py (-1359635751/5000000000) (-679795571/2500000000) pt126.1 hd11.1 (by norm_num)) (imul_px (-1559053/200000000) (1559053/200000000) pt126.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4822602943/5000000000) := sin_encl2 _ (3781/2048) (iadd (600052199/625000000) (4822602943/5000000000) (imul_nn (962286267/1000000000) (12028973/12500000) pt126.2 hd11.1 (by norm_num)) (imul_nx (-11013743/5000000000) (11013743/5000000000) pt126.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1320614817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4822602943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-45375789/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-672801017/10000000000) := imul_px (-45375789/625000000) (-672801017/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1222811451/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (125169469/500000000) := imul_nn (1222811451/5000000000) (125169469/500000000) hp11 hs11 (by norm_num)
  have hS11 : (2025825877/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1306757663/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1637173381/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3850699927/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp130 rp131 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141219729814152578083/4096000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (141219729814152578083/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (99775/32768) (100321/32768) hx12r (by norm_num)
  have hd12 := dtrig _ (6253/2048) (273/32768) (by norm_num) hx12
  have hc12r : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244160079/1250000000) := cos_encl2 _ (6253/2048) (isub (-1246041489/1250000000) (-1244160079/1250000000) (imul_py (-4980489561/5000000000) (-4980316711/5000000000) pt129.1 hd12.1 (by norm_num)) (imul_px (-735279/1000000000) (735279/1000000000) pt129.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30173067/312500000) := sin_encl2 _ (6253/2048) (iadd (31981269/400000000) (30173067/312500000) (imul_nn (882519619/10000000000) (3530201/40000000) pt129.2 hd12.1 (by norm_num)) (imul_nx (-41493947/5000000000) (41493947/5000000000) pt129.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1244160079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30173067/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-123183723/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1206328073/5000000000) := imul_px (-123183723/500000000) (-1206328073/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (193804957/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (29829109/1250000000) := imul_nn (193804957/10000000000) (29829109/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-437848583/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (10042959/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3468151719/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4089332799/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp133 rp134 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14576863693394735933/409600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (14576863693394735933/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (544607/131072) (546849/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8527/2048) (1121/131072) (by norm_num) hx13
  have hc13r : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642950981/1250000000) := cos_encl2 _ (8527/2048) (isub (-5289729703/10000000000) (-642950981/1250000000) (imul_py (-5216764173/10000000000) (-2608286689/5000000000) pt132.1 hd13.1 (by norm_num)) (imul_nx (-7296553/1000000000) (7296553/1000000000) pt132.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697301131/2000000000) := sin_encl2 _ (8527/2048) (iadd (-1715210193/2000000000) (-1697301131/2000000000) (imul_py (-8531434321/10000000000) (-8531122299/10000000000) pt132.2 hd13.1 (by norm_num)) (imul_nx (-11154161/2500000000) (11154161/2500000000) pt132.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-642950981/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697301131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-624900197/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1191164467/10000000000) := imul_px (-624900197/5000000000) (-1191164467/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2026257007/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-982658893/5000000000) := imul_px (-2026257007/10000000000) (-982658893/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1687648977/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-990305287/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (180236839/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2124015013/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp136 rp137 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18747533387426941789/512000000000000000) := imul_nn (468465664223161979/12800000000000000) (18747533387426941789/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1363369/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10633/2048) (2345/262144) (by norm_num) hx14
  have hc14r : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (469277169/1000000000) := cos_encl2 _ (10633/2048) (isub (4533854629/10000000000) (469277169/1000000000) (imul_nn (2306610433/5000000000) (4613405453/10000000000) pt135.1 hd14.1 (by norm_num)) (imul_nx (-79366237/10000000000) (79366237/10000000000) pt135.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2207651841/2500000000) := sin_encl2 _ (10633/2048) (iadd (-1782700093/2000000000) (-2207651841/2500000000) (imul_py (-8872231407/10000000000) (-4435938211/5000000000) pt135.2 hd14.1 (by norm_num)) (imul_px (-20634529/5000000000) (20634529/5000000000) pt135.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (469277169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2207651841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1006505471/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (212697663/2000000000) := imul_nn (1006505471/10000000000) (212697663/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2020001017/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-980187429/5000000000) := imul_px (-2020001017/10000000000) (-980187429/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-340571753/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (18295757/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-115621261/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32728031/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp139 rp140 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (601176566323791029/16000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (601176566323791029/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6457233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12593/2048) (9617/1048576) (by norm_num) hx15
  have hc15r : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480570959/2500000000) := cos_encl2 _ (12593/2048) (isub (9897313771/10000000000) (2480570959/2500000000) (imul_nn (1981918081/2000000000) (4955003601/5000000000) pt138.1 hd15.1 (by norm_num)) (imul_nx (-6138317/5000000000) (6138317/5000000000) pt138.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436757/19531250) := sin_encl2 _ (12593/2048) (iadd (-1429454867/10000000000) (-2436757/19531250) (imul_py (-10708523/80000000) (-334627269/2500000000) pt138.2 hd15.1 (by norm_num)) (imul_px (-22722373/2500000000) (22722373/2500000000) pt138.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2480570959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2436757/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (13202541/62500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1081510283/5000000000) := imul_nn (13202541/62500000) (1081510283/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-155807893/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-66570583/2500000000) := imul_px (-155807893/5000000000) (-66570583/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (715631527/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1118101797/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-889722091/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-102642177/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp142 rp143 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39392247418414964439/1024000000000000000) := imul_nn (19686766222256897621/512000000000000000) (39392247418414964439/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (394053/524288) (403643/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (779/1024) (4795/524288) (by norm_num) hx16
  have hc16r : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1826575287/2500000000) := cos_encl2 _ (779/1024) (isub (448742873/625000000) (1826575287/2500000000) (imul_nn (7242942093/10000000000) (7243245023/10000000000) pt141.1 hd16.1 (by norm_num)) (imul_px (-504449/80000000) (504449/80000000) pt141.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (435052313/625000000) := sin_encl2 _ (779/1024) (iadd (1365611807/2000000000) (435052313/625000000) (imul_nn (6894303847/10000000000) (1723648049/2500000000) pt141.2 hd16.1 (by norm_num)) (imul_px (-16561203/2500000000) (16561203/2500000000) pt141.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1826575287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (435052313/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1477041059/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (191995229/1250000000) := imul_nn (1477041059/10000000000) (191995229/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1404663471/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (292667377/2000000000) := imul_nn (1404663471/10000000000) (292667377/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2908304113/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1886082713/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (25747069/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (340173677/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-825161187/5000000000) (-1249661923/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (357064577/500000000) (18879306873/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (1477041059/625000000) (191995229/78125000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (2912362611/1000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (21102517131/5000000000) := iadd (2912362611/1000000000) (21102517131/5000000000) (iadd (2745484583/5000000000) (352592899/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20166419291/5000000000) (52337874347/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-119060787/2000000000) (-110631937/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (1404663471/625000000) (292667377/125000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (2142589037/1250000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (15229281373/5000000000) := isub (2142589037/1250000000) (15229281373/5000000000) (isub (5069262807/1250000000) (26466589141/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-335991651/5000000000) (-3966663/62500000) hM hr16 (by norm_num)
  have u2 := imul_nn (4870025867/2500000000) (1015172101/500000000) hT hi16 (by norm_num)
  have hY := iadd (9404060083/5000000000) (983438797/500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20483847733/10000000000) (21311095429/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-20006559/312500000) (-120713267/2000000000) hM hi16 (by norm_num)
  have hYI := isub (5271853517/2500000000) (21951305317/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1927583618761/10000000000) (-1925676736831/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8667602539/5000000000) (4877843857/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-296069486641/10000000000) (-142215180333/5000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (2435012933/10000000000) (571034307/2000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-73408618427/2500000000) (-281575189131/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1280240483/5000000000) (599374559/2000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-141035210413/5000000000) (-135246388459/5000000000) hw hi16 (by norm_num)
  have hZI := isub (68263314471/2500000000) (285067293621/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8879945961/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (244800287/78125000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7587212021/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (53498953/25000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8879945961/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7587212021/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (9/16) (73/128) (56831/4096) (1763489/8388608) (8879945961/5000000000) (7587212021/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (56831/4096) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56831/4096) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp100 rp101 h1 h2
  have hx2r : (19696123709174662317/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (19696123709174662317/2048000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3496017/1048576) (3500975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6833/2048) (2479/1048576) (by norm_num) hx2
  have hc2r : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961239081/2000000000) := cos_encl2 _ (6833/2048) (isub (-490768849/500000000) (-1961239081/2000000000) (imul_py (-4905399951/5000000000) (-9810772483/10000000000) pt144.1 hd2.1 (by norm_num)) (imul_nx (-2288539/5000000000) (2288539/5000000000) pt144.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956414263/5000000000) := sin_encl2 _ (6833/2048) (iadd (-979611257/5000000000) (-956414263/5000000000) (imul_py (-968014113/5000000000) (-968011407/5000000000) pt144.2 hd2.1 (by norm_num)) (imul_nx (-1449643/625000000) (1449643/625000000) pt144.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961239081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-956414263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-332313279/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-206380801/312500000) := imul_px (-332313279/500000000) (-206380801/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-1326644223/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-644117017/5000000000) := imul_px (-1326644223/10000000000) (-644117017/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (167686721/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (106119199/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1326644223/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-644117017/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (31217617488622196459/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (31217617488622196459/2048000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1403257/524288) (1407111/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5489/2048) (1927/524288) (by norm_num) hx3
  have hc3r : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8937801537/10000000000) := cos_encl2 _ (5489/2048) (isub (-1121323699/1250000000) (-8937801537/10000000000) (imul_py (-4477112903/5000000000) (-8954165323/10000000000) pt145.1 hd3.1 (by norm_num)) (imul_px (-8181893/5000000000) (8181893/5000000000) pt145.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4485083437/10000000000) := sin_encl2 _ (5489/2048) (iadd (4419231549/10000000000) (4485083437/10000000000) (imul_nn (556517807/1250000000) (445217253/1000000000) pt145.2 hd3.1 (by norm_num)) (imul_nx (-32910907/10000000000) (32910907/10000000000) pt145.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8937801537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4485083437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-483548923/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4776638573/10000000000) := imul_px (-483548923/1000000000) (-4776638573/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1180887257/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (483526137/2000000000) := imul_nn (1180887257/5000000000) (483526137/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-148175481/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-276164841/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1035130291/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1129396651/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (39392247418375751049/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (39392247418375751049/2048000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (100909/262144) (103379/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (399/1024) (1235/262144) (by norm_num) hx4
  have hc4r : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4634161279/5000000000) := cos_encl2 _ (399/1024) (isub (4616214019/5000000000) (4634161279/5000000000) (imul_nn (9250323969/10000000000) (9250426627/10000000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-17895931/10000000000) (17895931/10000000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3842212441/10000000000) := sin_encl2 _ (399/1024) (iadd (234688123/625000000) (3842212441/10000000000) (imul_nn (1899295063/5000000000) (3798632283/10000000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-21790079/5000000000) (21790079/5000000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4634161279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3842212441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (16357371/39062500) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4249546037/10000000000) := imul_nn (16357371/39062500) (4249546037/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (425783317/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (352332551/2000000000) := imul_nn (425783317/2500000000) (352332551/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1352866083/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (358590229/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2738263559/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1445529703/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp109 rp110 h1 h2
  have hx5r : (91465966001489313777/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (91465966001489313777/4096000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3650093/1048576) (3661267/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1785/512) (5587/1048576) (by norm_num) hx5
  have hc5r : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393508769/10000000000) := cos_encl2 _ (1785/512) (isub (-4714827641/5000000000) (-9393508769/10000000000) (imul_py (-1176456103/1250000000) (-9411515227/10000000000) pt147.1 hd5.1 (by norm_num)) (imul_nx (-9003229/5000000000) (9003229/5000000000) pt147.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832320581/2500000000) := sin_encl2 _ (1785/512) (iadd (-1714812093/5000000000) (-832320581/2500000000) (imul_py (-3379477241/10000000000) (-3379429269/10000000000) pt147.2 hd5.1 (by norm_num)) (imul_nx (-10029389/2000000000) (10029389/2000000000) pt147.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9393508769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-832320581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3813513821/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-150057033/400000000) := imul_px (-3813513821/10000000000) (-150057033/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-69349933/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1329594297/10000000000) := imul_px (-69349933/500000000) (-1329594297/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-221556331/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-882703993/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1351264899/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1561465109/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp112 rp113 h1 h2
  have hx6r : (101827482395646513551/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (101827482395646513551/4096000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6302641/1048576) (6315087/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6161/1024) (6223/1048576) (by norm_num) hx6
  have hc6r : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9662399193/10000000000) := cos_encl2 _ (6161/1024) (isub (2407740197/2500000000) (9662399193/10000000000) (imul_nn (1205824381/1250000000) (9646764933/10000000000) pt148.1 hd6.1 (by norm_num)) (imul_nx (-781713/500000000) (781713/500000000) pt148.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1288538397/5000000000) := sin_encl2 _ (6161/1024) (iadd (-672906199/2500000000) (-1288538397/5000000000) (imul_py (-329296749/1250000000) (-1317163799/5000000000) pt148.2 hd6.1 (by norm_num)) (imul_px (-14312701/2500000000) (14312701/2500000000) pt148.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9662399193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1288538397/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3466411237/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3526753337/10000000000) := imul_nn (3466411237/10000000000) (3526753337/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-49121841/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-927551067/10000000000) := imul_px (-49121841/500000000) (-927551067/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1179314791/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (41313271/156250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (368828079/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (316957021/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (110588019680909412949/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (110588019680909412949/4096000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (61145/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3835/2048) (215/32768) (by norm_num) hx7
  have hc7r : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1454660523/5000000000) := cos_encl2 _ (3835/2048) (isub (-3034681077/10000000000) (-1454660523/5000000000) (imul_py (-2972033049/10000000000) (-1485984537/5000000000) pt149.1 hd7.1 (by norm_num)) (imul_px (-15662007/2500000000) (15662007/2500000000) pt149.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (597977659/625000000) := sin_encl2 _ (3835/2048) (iadd (9528436339/10000000000) (597977659/625000000) (imul_nn (4773968339/5000000000) (1909628441/2000000000) pt149.2 hd7.1 (by norm_num)) (imul_nx (-19500339/10000000000) (19500339/10000000000) pt149.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1454660523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (597977659/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-507826819/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-959006309/10000000000) := imul_px (-507826819/5000000000) (-959006309/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (196305049/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (400264917/1250000000) := imul_nn (196305049/625000000) (400264917/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (167871993/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (337008607/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3509708863/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1918016689/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp118 rp119 h1 h2
  have hx8r : (118176742255153622731/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (118176742255153622731/4096000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3899653/1048576) (3914491/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7631/2048) (7419/1048576) (by norm_num) hx8
  have hc8r : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300734551/10000000000) := cos_encl2 _ (7631/2048) (isub (-2094755441/2500000000) (-8300734551/10000000000) (imul_py (-8339982533/10000000000) (-4169886891/5000000000) pt150.1 hd8.1 (by norm_num)) (imul_nx (-39039231/10000000000) (39039231/10000000000) pt150.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5458524759/10000000000) := sin_encl2 _ (7631/2048) (iadd (-1394169697/2500000000) (-5458524759/10000000000) (imul_py (-1379417707/2500000000) (-5517532719/10000000000) pt150.2 hd8.1 (by norm_num)) (imul_nx (-1475199/250000000) (1475199/250000000) pt150.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300734551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5458524759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2601389813/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2535553557/10000000000) := imul_px (-2601389813/10000000000) (-2535553557/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-346272293/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-833684163/5000000000) := imul_px (-346272293/2000000000) (-833684163/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1258413869/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-425255261/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (889173699/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (542166263/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (31217617488635381251/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (31217617488635381251/1024000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1403257/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5489/1024) (1927/262144) (by norm_num) hx9
  have hc9r : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (380890123/625000000) := cos_encl2 _ (5489/1024) (isub (597685887/1000000000) (380890123/625000000) (imul_nn (6035468883/10000000000) (1207126391/2000000000) pt151.1 hd9.1 (by norm_num)) (imul_nx (-58610013/10000000000) (58610013/10000000000) pt151.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7928568753/10000000000) := sin_encl2 _ (5489/1024) (iadd (-8017519089/10000000000) (-7928568753/10000000000) (imul_py (-7973151631/10000000000) (-7972936211/10000000000) pt151.2 hd9.1 (by norm_num)) (imul_px (-22183729/5000000000) (22183729/5000000000) pt151.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (380890123/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7928568753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1707089613/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1770754977/10000000000) := imul_nn (1707089613/10000000000) (1770754977/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1164793087/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-141533137/625000000) := imul_px (-1164793087/5000000000) (-141533137/625000000) hp9 hs9 (by norm_num)
  have hS9 : (14021117/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (184048891/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-68904847/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4793257/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp124 rp125 h1 h2
  have hx10r : (13085821341989143441/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (13085821341989143441/409600000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (34857/65536) (35863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1105/2048) (503/65536) (by norm_num) hx10
  have hc10r : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (269338337/312500000) := cos_encl2 _ (1105/2048) (isub (2134927901/2500000000) (269338337/312500000) (imul_nn (2144785711/2500000000) (1072424443/1250000000) pt152.1 hd10.1 (by norm_num)) (imul_px (-985781/250000000) (985781/250000000) pt152.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601677369/5000000000) := sin_encl2 _ (1105/2048) (iadd (126787669/250000000) (2601677369/5000000000) (imul_nn (321084693/625000000) (513750641/1000000000) pt152.2 hd10.1 (by norm_num)) (imul_px (-8231041/1250000000) (8231041/1250000000) pt152.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (269338337/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2601677369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (57420957/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (472039519/2000000000) := imul_nn (57420957/250000000) (472039519/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (682015471/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (142489757/1000000000) := imul_nn (682015471/5000000000) (142489757/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (343189253/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (65608841/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (406396083/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (132903243/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp127 rp128 h1 h2
  have hx11r : (68137393124175485827/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (68137393124175485827/2048000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1944355/1048576) (1961181/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1907/1024) (8413/1048576) (by norm_num) hx11
  have hc11r : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2797032539/10000000000) := cos_encl2 _ (1907/1024) (isub (-2950820491/10000000000) (-2797032539/10000000000) (imul_py (-2873972767/10000000000) (-2873880263/10000000000) pt153.1 hd11.1 (by norm_num)) (imul_px (-19211931/2500000000) (19211931/2500000000) pt153.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9601173303/10000000000) := sin_encl2 _ (1907/1024) (iadd (9554747743/10000000000) (9601173303/10000000000) (imul_nn (478890319/500000000) (4789057333/5000000000) pt153.2 hd11.1 (by norm_num)) (imul_nx (-23058637/10000000000) (23058637/10000000000) pt153.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2797032539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9601173303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-30635127/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-356244363/5000000000) := imul_px (-30635127/400000000) (-356244363/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1216941519/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (4867111/19531250) := imul_nn (1216941519/5000000000) (4867111/19531250) hp11 hs11 (by norm_num)
  have hS11 : (1979635849/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (641988331/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (811668801/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1910496631/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp130 rp131 h1 h2
  have hx12r : (141219729814048577353/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (141219729814048577353/4096000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802565/262144) (806907/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6287/2048) (2171/262144) (by norm_num) hx12
  have hc12r : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9967976907/10000000000) := cos_encl2 _ (6287/2048) (isub (-9980196063/10000000000) (-9967976907/10000000000) (imul_py (-9974257511/10000000000) (-9973915459/10000000000) pt154.1 hd12.1 (by norm_num)) (imul_px (-742319/1250000000) (742319/1250000000) pt154.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (99959037/1250000000) := sin_encl2 _ (6287/2048) (iadd (158609983/2500000000) (99959037/1250000000) (imul_nn (358521909/5000000000) (71706841/1000000000) pt154.2 hd12.1 (by norm_num)) (imul_nx (-41301943/5000000000) (41301943/5000000000) pt154.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9967976907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (99959037/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1233303343/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-483243699/2000000000) := imul_px (-1233303343/5000000000) (-483243699/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (153787023/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (197639107/10000000000) := imul_nn (153787023/10000000000) (197639107/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-486970837/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (151734829/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3400462227/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4018632369/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp133 rp134 h1 h2
  have hx13r : (145768636933843301769/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (145768636933843301769/4096000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1093695/262144) (1098177/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4281/1024) (2241/262144) (by norm_num) hx13
  have hc13r : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15613559/31250000) := cos_encl2 _ (4281/1024) (isub (-5143893047/10000000000) (-15613559/31250000) (imul_py (-2535104299/5000000000) (-5070023329/10000000000) pt155.1 hd13.1 (by norm_num)) (imul_nx (-73684449/10000000000) (73684449/10000000000) pt155.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715135801/2000000000) := sin_encl2 _ (4281/1024) (iadd (-8662681717/10000000000) (-1715135801/2000000000) (imul_py (-8619337839/10000000000) (-8619022883/10000000000) pt155.2 hd13.1 (by norm_num)) (imul_nx (-21671939/5000000000) (21671939/5000000000) pt155.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-15613559/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1715135801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1215343679/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1157059697/10000000000) := imul_px (-1215343679/10000000000) (-1157059697/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-511681297/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-397193737/2000000000) := imul_px (-511681297/2500000000) (-397193737/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-425578629/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-251331217/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1353737039/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (508165921/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp136 rp137 h1 h2
  have hx14r : (1874753338741392749/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (1874753338741392749/51200000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2726411/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2667/512) (4597/524288) (by norm_num) hx14
  have hc14r : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2420719631/5000000000) := cos_encl2 _ (2667/512) (isub (4687076467/10000000000) (2420719631/5000000000) (imul_nn (2382083147/5000000000) (952869887/2000000000) pt156.1 hd14.1 (by norm_num)) (imul_nx (-77089827/10000000000) (77089827/10000000000) pt156.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749985103/10000000000) := sin_encl2 _ (2667/512) (iadd (-8833871479/10000000000) (-8749985103/10000000000) (imul_py (-4396048637/5000000000) (-2197939827/2500000000) pt156.2 hd14.1 (by norm_num)) (imul_px (-8354841/2000000000) (8354841/2000000000) pt156.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2420719631/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749985103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (260130093/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1097179753/10000000000) := imul_nn (260130093/2500000000) (1097179753/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1000977643/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1942476899/10000000000) := imul_px (-1000977643/5000000000) (-1942476899/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-20681067/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (18370977/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-648218247/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18037357/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp139 rp140 h1 h2
  have hx15r : (153901200978786332201/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (153901200978786332201/4096000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3228325/524288) (3237723/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12629/2048) (4699/524288) (by norm_num) hx15
  have hc15r : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9942438461/10000000000) := cos_encl2 _ (12629/2048) (isub (396846861/400000000) (9942438461/10000000000) (imul_nn (310362673/312500000) (198640089/200000000) pt157.1 hd15.1 (by norm_num)) (imul_nx (-10434011/10000000000) (10434011/10000000000) pt157.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-21502091/200000000) := sin_encl2 _ (12629/2048) (iadd (-626592549/5000000000) (-21502091/200000000) (imul_py (-291042051/2500000000) (-291030361/2500000000) pt157.2 hd15.1 (by norm_num)) (imul_px (-44508447/5000000000) (44508447/5000000000) pt157.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9942438461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-21502091/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (132343661/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1083707099/5000000000) := imul_nn (132343661/625000000) (1083707099/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-273189639/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-229462049/10000000000) := imul_px (-273189639/10000000000) (-229462049/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (90981527/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2259269083/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-460703943/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-136011/9765625) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp142 rp143 h1 h2
  have hx16r : (78784494836777814851/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (78784494836777814851/2048000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (403415/524288) (413225/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1595/2048) (4905/524288) (by norm_num) hx16
  have hc16r : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (448951599/625000000) := cos_encl2 _ (1595/2048) (isub (3525740713/5000000000) (448951599/625000000) (imul_nn (3558598881/5000000000) (55605541/78125000) pt158.1 hd16.1 (by norm_num)) (imul_px (-4107271/625000000) (4107271/625000000) pt158.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3545453757/5000000000) := sin_encl2 _ (1595/2048) (iadd (1739355937/2500000000) (3545453757/5000000000) (imul_nn (7024011927/10000000000) (1404863867/2000000000) pt158.2 hd16.1 (by norm_num)) (imul_px (-66588179/10000000000) (66588179/10000000000) pt158.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (448951599/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3545453757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1450625767/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1510088361/10000000000) := imul_nn (1450625767/10000000000) (1510088361/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (5590923/39062500) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (745340431/5000000000) := imul_nn (5590923/39062500) (745340431/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2906330199/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (942339361/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (254934201/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (675702799/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp160 rp161 h1 h2
  have hx17r : (40253586889001347589/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (40253586889001347589/1024000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (422321/262144) (427343/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3319/2048) (2511/262144) (by norm_num) hx17
  have hc17r : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80438879/2000000000) := cos_encl2 _ (3319/2048) (isub (-593553741/10000000000) (-80438879/2000000000) (imul_py (-497885489/10000000000) (-497862647/10000000000) pt159.1 hd17.1 (by norm_num)) (imul_px (-23917063/2500000000) (23917063/2500000000) pt159.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992366911/10000000000) := sin_encl2 _ (3319/2048) (iadd (9982370523/10000000000) (9992366911/10000000000) (imul_nn (4993569811/5000000000) (2496899453/2500000000) pt159.2 hd17.1 (by norm_num)) (imul_nx (-4769099/10000000000) (4769099/10000000000) pt159.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-80438879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992366911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-60297997/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-79927321/10000000000) := imul_px (-60297997/5000000000) (-79927321/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1983777373/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1015105571/5000000000) := imul_nn (1983777373/10000000000) (1015105571/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (557146841/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3689430123/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (99745831/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (169080837/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1614125679/10000000000) (-598497583/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (34598726327/10000000000) (46941397609/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-1025065949/5000000000) (-1358764457/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (989903/320000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (22192818993/5000000000) := iadd (989903/320000) (22192818993/5000000000) (iadd (4123075081/1250000000) (45744402443/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38651381983/10000000000) (51214262191/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-369864331/2500000000) (-535744209/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (33724215341/10000000000) (17256794707/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (5209280987/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (9484752087/5000000000) := isub (5209280987/10000000000) (9484752087/5000000000) (isub (39722870401/10000000000) (10538743903/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (3434377/1000000000) (13190187/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (27524426729/10000000000) (14091033339/5000000000) hT hi17 (by norm_num)
  have hY := iadd (27558770499/10000000000) (14117413713/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1674034919/10000000000) (-221794413/2000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-7105739/80000000) (-852404339/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-41081529/500000000) (-22075469/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-77176529789/400000000) (-1927505493759/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2167930603/1250000000) (9760322571/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1925754379/1250000000) (23267950809/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (3440553341/10000000000) (3963103127/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (18846588373/10000000000) (1701940871/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-235411161/10000000000) (-34655377/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-391711626697/10000000000) (-76474835697/2000000000) hw hi17 (by norm_num)
  have hZI := isub (95534691831/2500000000) (391573005189/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8454720137/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (3842467287/1250000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7192887583/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (1064989749/500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8454720137/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7192887583/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (9/16) (73/128) (28429/2048) (3408731/16777216) (8454720137/5000000000) (7192887583/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp163 rp164 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt162.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt162.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt162.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt162.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-827054993/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-656872433/1000000000) := imul_px (-827054993/1250000000) (-656872433/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1318457053/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4883547/39062500) := imul_px (-1318457053/10000000000) (-4883547/39062500) hp2 hs2 (by norm_num)
  have hS2 : (422945007/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (343127567/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1318457053/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4883547/39062500) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp166 rp167 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt165.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt165.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt165.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt165.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2397487083/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4718734021/10000000000) := imul_px (-2397487083/5000000000) (-4718734021/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (117007869/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2431049831/10000000000) := imul_nn (117007869/500000000) (2431049831/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-141141411/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1287458351/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1021700327/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1180861799/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp169 rp170 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt168.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt168.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt168.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt168.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2071428651/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2109938153/5000000000) := imul_nn (2071428651/5000000000) (2109938153/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (822627817/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (17415793/100000000) := imul_nn (822627817/5000000000) (17415793/100000000) hp4 hs4 (by norm_num)
  have hS4 : (341430399/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (586483591/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2666955961/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2922441099/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp172 rp173 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt171.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt171.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt171.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt171.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-756007473/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1852303529/5000000000) := imul_px (-756007473/2000000000) (-1852303529/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-342392847/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-318277727/2500000000) := imul_px (-342392847/2500000000) (-318277727/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1048594173/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-772189103/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1297384573/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1649330191/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp175 rp176 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt174.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt174.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt174.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt174.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (851675957/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3477999317/10000000000) := imul_nn (851675957/2500000000) (3477999317/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-201941433/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-228584831/2500000000) := imul_px (-201941433/2000000000) (-228584831/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (471621931/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1352905107/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8989919/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (734990867/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp178 rp179 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt177.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt177.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt177.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt177.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-100038979/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-905027773/10000000000) := imul_px (-100038979/1000000000) (-905027773/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (773373197/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3165922999/10000000000) := imul_nn (773373197/2500000000) (3165922999/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (271543973/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1800782441/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (845292549/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1950456933/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp181 rp182 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt180.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt180.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt180.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt180.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2582269289/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-623658703/2500000000) := imul_px (-2582269289/10000000000) (-623658703/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-85183599/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-802914407/5000000000) := imul_px (-85183599/500000000) (-802914407/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-76534339/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-693852371/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (209687277/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (573771263/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp184 rp185 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt183.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt183.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt183.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt183.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1644884027/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (435189071/2500000000) := imul_nn (1644884027/10000000000) (435189071/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2314883747/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-445197733/2000000000) := imul_px (-2314883747/10000000000) (-445197733/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (420334603/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1046903913/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-637385531/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (69096387/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp187 rp188 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt186.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt186.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt186.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt186.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2256111029/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2339139841/10000000000) := imul_nn (2256111029/10000000000) (2339139841/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (326086541/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (43726399/312500000) := imul_nn (326086541/2500000000) (43726399/312500000) hp10 hs10 (by norm_num)
  have hS10 : (41819463/156250000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1693021877/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (666960633/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (293668231/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp190 rp191 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt189.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt189.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt189.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt189.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-37608837/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-661237271/10000000000) := imul_px (-37608837/500000000) (-661237271/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2388577159/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2456903937/10000000000) := imul_nn (2388577159/10000000000) (2456903937/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (481067223/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2724806483/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (23871389/78125000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (981311273/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp193 rp194 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt192.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt192.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt192.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt192.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-60484983/250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-295790127/1250000000) := imul_px (-60484983/250000000) (-295790127/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (1890479/125000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (58382249/2500000000) := imul_nn (1890479/125000000) (58382249/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-123782607/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (358485467/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (200423507/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (519846761/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp196 rp197 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt195.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt195.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt195.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt195.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1224772157/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-283375293/2500000000) := imul_px (-1224772157/10000000000) (-283375293/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1003346917/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-192654989/1000000000) := imul_px (-1003346917/5000000000) (-192654989/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-343980517/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-155003141/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (600041139/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1116112099/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp199 rp200 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (468465664223161979/12800000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2717195/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5325/1024) (9205/524288) (by norm_num) hx14
  have hc14r : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841985461/10000000000) := cos_encl2 _ (5325/1024) (isub (2265538203/5000000000) (4841985461/10000000000) (imul_nn (937233949/2000000000) (2343446061/5000000000) pt198.1 hd14.1 (by norm_num)) (imul_nx (-155093339/10000000000) (155093339/10000000000) pt198.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749981377/10000000000) := sin_encl2 _ (5325/1024) (iadd (-8915919759/10000000000) (-8749981377/10000000000) (imul_py (-4416815659/5000000000) (-4416134909/5000000000) pt198.2 hd14.1 (by norm_num)) (imul_px (-82288441/10000000000) (82288441/10000000000) pt198.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841985461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749981377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (246340517/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1074911263/10000000000) := imul_nn (246340517/2500000000) (1074911263/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-79172667/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1902836981/10000000000) := imul_px (-79172667/400000000) (-1902836981/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-734540517/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (149947779/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-779234397/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (329387217/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp202 rp203 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6475665/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12611/2048) (18833/1048576) (by norm_num) hx15
  have hc15r : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242983141/1250000000) := cos_encl2 _ (12611/2048) (isub (1979462539/2000000000) (1242983141/1250000000) (imul_nn (9919788797/10000000000) (4960694513/5000000000) pt201.1 hd15.1 (by norm_num)) (imul_nx (-11238051/5000000000) (11238051/5000000000) pt201.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268254923/2500000000) := sin_encl2 _ (12611/2048) (iadd (-1429608711/10000000000) (-268254923/2500000000) (imul_py (-1251415123/10000000000) (-7820083/62500000) pt201.2 hd15.1 (by norm_num)) (imul_px (-44548397/2500000000) (44548397/2500000000) pt201.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1242983141/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-268254923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (258523039/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2122345089/10000000000) := imul_nn (258523039/1250000000) (2122345089/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-305125119/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-56055683/2500000000) := imul_px (-305125119/10000000000) (-56055683/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (266728759/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2422240647/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-271089879/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (21032897/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp205 rp206 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (19686766222256897621/512000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (197027/262144) (206685/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1577/2048) (4829/262144) (by norm_num) hx16
  have hc16r : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (913401199/1250000000) := cos_encl2 _ (1577/2048) (isub (3524756907/5000000000) (913401199/1250000000) (imul_nn (287110107/400000000) (7178970731/10000000000) pt204.1 hd16.1 (by norm_num)) (imul_px (-128238861/10000000000) (128238861/10000000000) pt204.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1418747533/2000000000) := sin_encl2 _ (1577/2048) (iadd (3414033191/5000000000) (1418747533/2000000000) (imul_nn (1392062289/2000000000) (3480746301/5000000000) pt204.2 hd16.1 (by norm_num)) (imul_px (-132245063/10000000000) (132245063/10000000000) pt204.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (913401199/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1418747533/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1419145881/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1503236163/10000000000) := imul_nn (1419145881/10000000000) (1503236163/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1374566039/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (729660403/5000000000) := imul_nn (1374566039/10000000000) (729660403/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (688197419/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (392547681/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (290206523/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1564485291/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp208 rp209 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (10058615674732243619/256000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1669295/1048576) (1708881/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3299/2048) (19793/1048576) (by norm_num) hx17
  have hc17r : (-147234401/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-211647401/10000000000) := cos_encl2 _ (3299/2048) (isub (-147234401/2500000000) (-211647401/10000000000) (imul_py (-400328163/10000000000) (-200128421/5000000000) pt207.1 hd17.1 (by norm_num)) (imul_px (-188609441/10000000000) (188609441/10000000000) pt207.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4991323463/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999540281/10000000000) := sin_encl2 _ (3299/2048) (iadd (4991323463/5000000000) (9999540281/10000000000) (imul_nn (9990203551/10000000000) (1248997957/1250000000) pt207.2 hd17.1 (by norm_num)) (imul_nx (-60453/80000000) (60453/80000000) pt207.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-147234401/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-211647401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4991323463/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9999540281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-58519309/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-20569763/5000000000) := imul_px (-58519309/5000000000) (-20569763/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1940403557/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1987192467/10000000000) := imul_nn (1940403557/10000000000) (1987192467/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1317875529/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (971084321/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (13941313/62500000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1775838879/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp211 rp212 h1 h2
  have hx18r : (5130771166733759503/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4108518935262775937/102400000000000000) := imul_nn (5130771166733759503/128000000000000000) (4108518935262775937/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2500889/1048576) (2541287/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1231/512) (20199/1048576) (by norm_num) hx18
  have hc18r : (-941549691/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3636007283/5000000000) := cos_encl2 _ (1231/512) (isub (-941549691/1250000000) (-3636007283/5000000000) (imul_py (-3701446401/5000000000) (-1850379823/2500000000) pt210.1 hd18.1 (by norm_num)) (imul_px (-64752363/5000000000) (64752363/5000000000) pt210.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6579033413/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6865488567/10000000000) := sin_encl2 _ (1231/512) (iadd (6579033413/10000000000) (6865488567/10000000000) (imul_nn (3360818659/5000000000) (3361442331/5000000000) pt210.2 hd18.1 (by norm_num)) (imul_nx (-28520781/2000000000) (28520781/2000000000) pt210.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-941549691/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3636007283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6579033413/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6865488567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-144889191/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1367571487/10000000000) := imul_px (-144889191/1000000000) (-1367571487/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (4833007/39062500) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1320608851/10000000000) := imul_nn (4833007/39062500) (1320608851/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (296714787/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2516765797/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (108370621/312500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4872286609/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp214 rp215 h1 h2
  have hx19r : (41813977943129251299/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10463431967343524393/256000000000000000) := imul_nn (41813977943129251299/1024000000000000000) (10463431967343524393/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3287125/1048576) (3327915/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (1615/512) (20395/1048576) (by norm_num) hx19
  have hc19r : (-5000831977/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997415349/5000000000) := cos_encl2 _ (1615/512) (isub (-5000831977/5000000000) (-4997415349/5000000000) (imul_py (-399967721/400000000) (-9997301627/10000000000) pt213.1 hd19.1 (by norm_num)) (imul_nx (-2470929/10000000000) (2470929/10000000000) pt213.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-321524979/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (67471417/10000000000) := sin_encl2 _ (1615/512) (iadd (-321524979/10000000000) (67471417/10000000000) (imul_py (-127038797/10000000000) (-25402953/2000000000) pt213.2 hd19.1 (by norm_num)) (imul_nx (-97243091/5000000000) (97243091/5000000000) pt213.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-5000831977/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4997415349/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-321524979/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (67471417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1865449359/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-910889571/5000000000) := imul_px (-1865449359/10000000000) (-910889571/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-59968879/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (6292179/5000000000) := imul_px (-59968879/10000000000) (6292179/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-678590211/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (138997331/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3407890993/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4884870967/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp217 rp218 h1 h2
  have hx20r : (42542394016726848849/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85165672804891882523/2048000000000000000) := imul_nn (42542394016726848849/1024000000000000000) (85165672804891882523/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4032559/1048576) (4074449/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (7917/2048) (20945/1048576) (by norm_num) hx20
  have hc20r : (-952886237/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7356937031/10000000000) := cos_encl2 _ (7917/2048) (isub (-952886237/1250000000) (-7356937031/10000000000) (imul_py (-7490760647/10000000000) (-187231657/250000000) pt216.1 hd20.1 (by norm_num)) (imul_nx (-132329249/10000000000) (132329249/10000000000) pt216.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3387232877/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6473892611/10000000000) := sin_encl2 _ (7917/2048) (iadd (-3387232877/5000000000) (-6473892611/10000000000) (imul_py (-6624839993/10000000000) (-1655879593/2500000000) pt216.2 hd20.1 (by norm_num)) (imul_nx (-149625761/10000000000) (149625761/10000000000) pt216.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-952886237/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7356937031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3387232877/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6473892611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1380822011/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-650891767/5000000000) := imul_px (-1380822011/10000000000) (-650891767/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-3834703/31250000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1145532001/10000000000) := imul_px (-3834703/31250000) (-1145532001/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1029706111/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-606796879/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2180786033/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1869669483/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp220 rp221 h1 h2
  have hx21r : (43235263138096952681/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (540954552387904333/12800000000000000) := imul_nn (43235263138096952681/1024000000000000000) (540954552387904333/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4742521/1048576) (4784775/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (1163/256) (21127/1048576) (by norm_num) hx21
  have hc21r : (-58897099/312500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-743584381/5000000000) := cos_encl2 _ (1163/256) (isub (-58897099/312500000) (-743584381/5000000000) (imul_py (-843054543/5000000000) (-421441711/2500000000) pt219.1 hd21.1 (by norm_num)) (imul_nx (-99299041/5000000000) (99299041/5000000000) pt219.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-395631963/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9820853981/10000000000) := sin_encl2 _ (1163/256) (iadd (-395631963/400000000) (-9820853981/10000000000) (imul_py (-9856826881/10000000000) (-394193047/400000000) pt219.2 hd21.1 (by norm_num)) (imul_nx (-16986097/5000000000) (16986097/5000000000) pt219.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-58897099/312500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-743584381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-395631963/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9820853981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-41502679/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-255830243/10000000000) := imul_px (-41502679/1250000000) (-255830243/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-43560577/250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-33788653/200000000) := imul_px (-43560577/250000000) (-33788653/200000000) hp21 hs21 (by norm_num)
  have hS21 : (-1195716827/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-431313561/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (438362953/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (512476579/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp223 rp224 h1 h2
  have hx22r : (43895893880128053973/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (87875245906549066377/2048000000000000000) := imul_nn (43895893880128053973/1024000000000000000) (87875245906549066377/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5419007/1048576) (5462017/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5313/1024) (21505/1048576) (by norm_num) hx22
  have hc22r : (4399808867/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2382667201/5000000000) := cos_encl2 _ (5313/1024) (isub (4399808867/10000000000) (2382667201/5000000000) (imul_nn (916417943/2000000000) (2291526777/5000000000) pt222.1 hd22.1 (by norm_num)) (imul_nx (-11392553/625000000) (11392553/625000000) pt222.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-8981940801/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4396043037/5000000000) := sin_encl2 _ (5313/1024) (iadd (-8981940801/10000000000) (-4396043037/5000000000) (imul_py (-8887948027/10000000000) (-69422491/78125000) pt222.2 hd22.1 (by norm_num)) (imul_px (-46996387/5000000000) (46996387/5000000000) pt222.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (4399808867/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (2382667201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-8981940801/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4396043037/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (46049539/625000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (204377653/2500000000) := imul_nn (46049539/625000000) (204377653/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1540884921/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-368080999/2500000000) := imul_px (-1540884921/10000000000) (-368080999/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-165464103/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-4511651/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-68907623/625000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (7219779/125000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (21923/131072) := rpow_mid 23 (by norm_num) rp226 rp227 h1 h2
  have hx23r : (22263576680198226703/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89138965064675306163/2048000000000000000) := imul_nn (22263576680198226703/512000000000000000) (89138965064675306163/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (758177/131072) (763615/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (11889/2048) (2719/131072) (by norm_num) hx23
  have hc23r : (2195446563/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (358981991/400000000) := cos_encl2 _ (11889/2048) (isub (2195446563/2500000000) (358981991/400000000) (imul_nn (8877212781/10000000000) (4439561623/5000000000) pt225.1 hd23.1 (by norm_num)) (imul_nx (-95426529/10000000000) (95426529/10000000000) pt225.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-149509957/312500000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4414946027/10000000000) := sin_encl2 _ (11889/2048) (iadd (-149509957/312500000) (-4414946027/10000000000) (imul_py (-287507951/625000000) (-919827487/2000000000) pt225.2 hd23.1 (by norm_num)) (imul_px (-11511963/625000000) (11511963/625000000) pt225.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2195446563/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (358981991/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-149509957/312500000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4414946027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (716644099/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1501076163/10000000000) := imul_nn (716644099/5000000000) (1501076163/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-100027673/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-45035613/625000000) := imul_px (-100027673/1250000000) (-45035613/625000000) hp23 hs23 (by norm_num)
  have hS23 : (-1729319/78125000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1455959653/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-237842919/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-4468359/312500000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (684713/4194304) := rpow_mid 24 (by norm_num) rp229 rp230 h1 h2
  have hx24r : (45131542444757761201/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90348892342987257647/2048000000000000000) := imul_nn (45131542444757761201/1024000000000000000) (90348892342987257647/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47829/524288) (69931/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (115/1024) (11051/524288) (by norm_num) hx24
  have hc24r : (9911175119/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490156629/2500000000) := cos_encl2 _ (115/1024) (isub (9911175119/10000000000) (2490156629/2500000000) (imul_nn (9934797097/10000000000) (4968502269/5000000000) pt228.1 hd24.1 (by norm_num)) (imul_px (-11810989/5000000000) (11810989/5000000000) pt228.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (910985427/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5195863/39062500) := sin_encl2 _ (115/1024) (iadd (910985427/10000000000) (5195863/39062500) (imul_nn (11204387/100000000) (224137531/2000000000) pt228.2 hd24.1 (by norm_num)) (imul_px (-209453273/10000000000) (209453273/10000000000) pt228.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9911175119/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (2490156629/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (910985427/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (5195863/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (394575567/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (203256919/1250000000) := imul_nn (394575567/2500000000) (203256919/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (29013923/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (108571623/5000000000) := imul_nn (29013923/2000000000) (108571623/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (339237359/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (616403001/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1757673737/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (37077879/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1324303323/10000000000) (-572463043/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-2439888021/1000000000) (514690929/5000000000) hT hI24 (by norm_num)
  have e3 := icmul (1183726701/312500000) (609770757/156250000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (12156070899/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (39482247263/10000000000) := iadd (12156070899/10000000000) (39482247263/10000000000) (iadd (-25723183533/10000000000) (91383763/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9409198701/5000000000) (42782521767/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (-31863803/10000000000) (377625217/5000000000) hM hI24 (by norm_num)
  have f3 := icmul (87041769/250000000) (325714869/625000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (1606463633/1250000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (3933271481/1000000000) := isub (1606463633/1250000000) (3933271481/1000000000) (isub (2257893371/1250000000) (4281438557/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-34934783/500000000) (-665846269/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (2011849221/10000000000) (3014240889/10000000000) hT hi24 (by norm_num)
  have hY := iadd (1313153561/10000000000) (117419731/500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2736019349/1250000000) (451436793/200000000) hT hr24 (by norm_num)
  have v2 := imul_py (-93303739/10000000000) (-61201243/10000000000) hM hi24 (by norm_num)
  have hYI := isub (4389871207/2000000000) (22665143389/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124206543/500000000) (-2406005859/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1929402258397/10000000000) (-1925665750503/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1218881607/625000000) (21689605713/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-313731486843/10000000000) (-151964131071/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (35364537/1250000000) (470975139/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-313448570547/10000000000) (-303457287003/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3078021767/10000000000) (1763424973/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-41895666923/10000000000) (-3491944863/1250000000) hw hi24 (by norm_num)
  have hZI := isub (31013580671/10000000000) (45422516869/10000000000) g3 g4 (by norm_num)
  have hPR2 : (309172203/312500000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (9442999837/2500000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (406705853/2500000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (14257876933/5000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (309172203/312500000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (406705853/2500000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (73/128) (37/64) (28429/2048) (684713/4194304) (309172203/312500000) (406705853/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp100 rp101 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt231.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt231.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt231.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt231.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6640533763/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-659829897/1000000000) := imul_px (-6640533763/10000000000) (-659829897/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-84745723/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1317151219/10000000000) := imul_px (-84745723/625000000) (-1317151219/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3359466237/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (340170103/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-84745723/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1317151219/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt232.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt232.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt232.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt232.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4852754903/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2397058951/5000000000) := imul_px (-4852754903/10000000000) (-2397058951/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2326703763/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2382172929/10000000000) := imul_nn (2326703763/10000000000) (2382172929/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-746644333/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-174052109/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (194154439/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (106502171/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt233.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt233.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt233.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt233.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (521485219/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4234377211/10000000000) := imul_nn (521485219/1250000000) (4234377211/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1739714177/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (224887723/1250000000) := imul_nn (1739714177/10000000000) (224887723/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1339296543/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2841960339/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (677621593/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1432061747/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp109 rp110 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt234.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt234.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt234.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt234.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1899509153/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1868154187/5000000000) := imul_px (-1899509153/5000000000) (-1868154187/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-57129323/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1369468949/10000000000) := imul_px (-57129323/400000000) (-1369468949/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-56021261/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-178869607/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1282253297/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (298930909/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp112 rp113 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt235.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt235.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt235.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt235.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1738744237/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (707514191/2000000000) := imul_nn (1738744237/5000000000) (707514191/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-29416137/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-886594693/10000000000) := imul_px (-29416137/312500000) (-886594693/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1178531627/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (66080573/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (340936913/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (152014963/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt236.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt236.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt236.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt236.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1057832089/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1000277687/10000000000) := imul_px (-1057832089/10000000000) (-1000277687/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (781836761/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3189077481/10000000000) := imul_nn (781836761/2500000000) (3189077481/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (259846233/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1642945233/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3468283957/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3797137333/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp118 rp119 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt237.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt237.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt237.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt237.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-25779157/100000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-100483589/400000000) := imul_px (-25779157/100000000) (-100483589/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-1766342489/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-6809171/40000000) := imul_px (-1766342489/10000000000) (-6809171/40000000) hp8 hs8 (by norm_num)
  have hS8 : (-255736907/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-217286123/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (425485367/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2094844583/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt238.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt238.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt238.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt238.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (870274927/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1804208231/10000000000) := imul_nn (870274927/5000000000) (1804208231/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2303817159/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2238871021/10000000000) := imul_px (-2303817159/10000000000) (-2238871021/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (461865319/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (935063739/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-601875691/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-72013219/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp124 rp125 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt239.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt239.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt239.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt239.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2275451663/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (584711623/2500000000) := imul_nn (2275451663/10000000000) (584711623/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1399055201/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1460036281/10000000000) := imul_nn (1399055201/10000000000) (1460036281/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1368658491/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3273910231/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (79717951/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1316009843/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp127 rp128 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt240.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt240.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt240.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt240.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-402207501/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-750729251/10000000000) := imul_px (-402207501/5000000000) (-750729251/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2421879697/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2480276143/10000000000) := imul_nn (2421879697/10000000000) (2480276143/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (96645099/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (126159049/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3219059207/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1898142993/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp130 rp131 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt241.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt241.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt241.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt241.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2468826043/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2419013349/10000000000) := imul_px (-2468826043/10000000000) (-2419013349/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (114560539/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (158150323/10000000000) := imul_nn (114560539/10000000000) (158150323/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-535924063/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (104167631/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1666809873/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3954436309/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp133 rp134 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt242.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt242.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt242.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt242.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-118180169/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-561669761/5000000000) := imul_px (-118180169/1000000000) (-561669761/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-516547387/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-501330417/2500000000) := imul_px (-516547387/2500000000) (-501330417/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1717725753/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1019171891/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (633715099/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1949114641/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp136 rp137 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt243.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt243.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt243.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt243.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1074727089/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (282992437/2500000000) := imul_nn (1074727089/10000000000) (282992437/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-495758313/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1923227563/10000000000) := imul_px (-495758313/2500000000) (-1923227563/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-80374833/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (112797857/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-357801527/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (12943539/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp139 rp140 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt244.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt244.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt244.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt244.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1060975011/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2171327191/10000000000) := imul_nn (1060975011/5000000000) (2171327191/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-46880187/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-4769207/250000000) := imul_px (-46880187/2000000000) (-4769207/250000000) hp15 hs15 (by norm_num)
  have hS15 : (739475679/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (285515631/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-950003989/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-82440601/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp142 rp143 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt245.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt245.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt245.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt245.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1423526283/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (5790913/39062500) := imul_nn (1423526283/10000000000) (5790913/39062500) hp16 hc16 (by norm_num)
  have hi16 : (1458654863/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (303543549/2000000000) := imul_nn (1458654863/10000000000) (303543549/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2902477641/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (470824847/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (254325437/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1352836543/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp160 rp161 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt246.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt246.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt246.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt246.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-78980773/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-29248819/2500000000) := imul_px (-78980773/5000000000) (-29248819/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1981266203/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (405665729/2000000000) := imul_nn (1981266203/10000000000) (405665729/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (548903219/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (7299207/20000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2489917077/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (845291297/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-399175383/2500000000) (-1179284259/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (34563404581/10000000000) (11739354353/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (-1342673141/5000000000) (-497229923/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (30281356767/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (43789213461/10000000000) := iadd (30281356767/10000000000) (43789213461/10000000000) (iadd (32966703049/10000000000) (45778133153/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19048791031/5000000000) (12671368109/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-147925977/1000000000) (-267471561/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (33681525451/10000000000) (6896317393/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4685881341/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (3696641351/2000000000) := isub (4685881341/10000000000) (3696641351/2000000000) (isub (19583734153/5000000000) (26082366103/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (50271407/10000000000) (69108177/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (27502644963/10000000000) (28169305413/10000000000) hT hi17 (by norm_num)
  have hY := iadd (2755291637/1000000000) (2823841359/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2193760387/10000000000) (-16240521/100000000) hT hr17 (by norm_num)
  have v2 := imul_py (-887393783/10000000000) (-851325321/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-671217533/5000000000) (-736658317/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-77249749589/400000000) (-1929335119723/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1735168457/1000000000) (2441239357/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (11286154741/5000000000) (30506224683/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (171891531/500000000) (1980654287/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (13005070051/5000000000) (34467533257/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-61699511/2000000000) (-12687907/625000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-391719699777/10000000000) (-47781580837/1250000000) hw hi17 (by norm_num)
  have hZI := isub (381944149141/10000000000) (78303338653/2000000000) g3 g4 (by norm_num)
  have hPR2 : (8144825329/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (30181713773/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6926485739/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (4214724753/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8144825329/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6926485739/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (9/16) (73/128) (56885/4096) (3408731/16777216) (8144825329/5000000000) (6926485739/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (56885/4096) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56885/4096) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp100 rp101 h1 h2
  have hx2r : (3942967736609951139/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (3942967736609951139/409600000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3505599/1048576) (3510849/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1713/512) (2625/1048576) (by norm_num) hx2
  have hc2r : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9787311787/10000000000) := cos_encl2 _ (1713/512) (isub (-9797491047/10000000000) (-9787311787/10000000000) (imul_py (-244810419/250000000) (-4896193037/5000000000) pt247.1 hd2.1 (by norm_num)) (imul_nx (-5074287/10000000000) (5074287/10000000000) pt247.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2002441127/10000000000) := sin_encl2 _ (1713/512) (iadd (-256434507/1250000000) (-2002441127/10000000000) (imul_py (-253370221/1250000000) (-405391083/2000000000) pt247.2 hd2.1 (by norm_num)) (imul_nx (-1532143/625000000) (1532143/625000000) pt247.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9787311787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2002441127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1658538629/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1647867017/2500000000) := imul_px (-1658538629/2500000000) (-1647867017/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-138911167/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-674292749/5000000000) := imul_px (-138911167/1000000000) (-674292749/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (841461371/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (852132983/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-138911167/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-674292749/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (6249456004083242053/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (6249456004083242053/409600000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2821811/1048576) (2829645/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5519/2048) (3917/1048576) (by norm_num) hx3
  have hc3r : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9002277713/10000000000) := cos_encl2 _ (5519/2048) (isub (-2258654929/2500000000) (-9002277713/10000000000) (imul_py (-9018480177/10000000000) (-2254604313/2500000000) pt248.1 hd3.1 (by norm_num)) (imul_px (-16139539/10000000000) (16139539/10000000000) pt248.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4354223061/10000000000) := sin_encl2 _ (5519/2048) (iadd (857363017/2000000000) (4354223061/10000000000) (imul_nn (540063/1250000) (2160267073/5000000000) pt248.2 hd3.1 (by norm_num)) (imul_nx (-6737783/2000000000) (6737783/2000000000) pt248.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9002277713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4354223061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-76093811/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4811096643/10000000000) := imul_px (-76093811/156250000) (-4811096643/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (458201409/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2347091961/10000000000) := imul_nn (458201409/2000000000) (2347091961/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-75207921/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1402564711/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7215163/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (998506463/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (7885935473225192583/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (7885935473225192583/409600000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (211325/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (835/2048) (2435/524288) (by norm_num) hx4
  have hc4r : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367948349/400000000) := cos_encl2 _ (835/2048) (isub (1145222313/1250000000) (367948349/400000000) (imul_nn (2295048527/2500000000) (9180293121/10000000000) pt249.1 hd4.1 (by norm_num)) (imul_px (-4603901/2500000000) (4603901/2500000000) pt249.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (801552429/2000000000) := sin_encl2 _ (835/2048) (iadd (3922445583/10000000000) (801552429/2000000000) (imul_nn (3965082481/10000000000) (3965125247/10000000000) pt249.2 hd4.1 (by norm_num)) (imul_px (-21318449/5000000000) (21318449/5000000000) pt249.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (367948349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (801552429/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4155442967/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (527203493/1250000000) := imul_nn (4155442967/10000000000) (527203493/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1779075853/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (367513531/2000000000) := imul_nn (1779075853/10000000000) (367513531/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2651284547/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2815063233/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (670242807/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1418037059/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp109 rp110 h1 h2
  have hx5r : (18310575129752140959/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (18310575129752140959/819200000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3671919/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7183/2048) (5777/1048576) (by norm_num) hx5
  have hc5r : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318778741/10000000000) := cos_encl2 _ (7183/2048) (isub (-9358327121/10000000000) (-9318778741/10000000000) (imul_py (-2334655949/2500000000) (-4669241033/5000000000) pt250.1 hd5.1 (by norm_num)) (imul_nx (-788133/400000000) (788133/400000000) pt250.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11015067/31250000) := sin_encl2 _ (7183/2048) (iadd (-906943927/2500000000) (-11015067/31250000) (imul_py (-3576325713/10000000000) (-715254287/2000000000) pt250.2 hd5.1 (by norm_num)) (imul_nx (-10289999/2000000000) (10289999/2000000000) pt250.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318778741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-11015067/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3784667493/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-372158137/1000000000) := imul_px (-3784667493/10000000000) (-372158137/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1467134523/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1407685509/10000000000) := imul_px (-1467134523/10000000000) (-1407685509/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-566691473/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-906518137/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (242767341/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1428388609/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp112 rp113 h1 h2
  have hx6r : (20384847481396955617/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (20384847481396955617/819200000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3163539/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6185/1024) (3181/524288) (by norm_num) hx6
  have hc6r : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860230201/5000000000) := cos_encl2 _ (6185/1024) (isub (9691066909/10000000000) (4860230201/5000000000) (imul_nn (2426418583/2500000000) (9705852979/10000000000) pt251.1 hd6.1 (by norm_num)) (imul_nx (-14607423/10000000000) (14607423/10000000000) pt251.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469728543/2000000000) := sin_encl2 _ (6185/1024) (iadd (-308307901/1250000000) (-469728543/2000000000) (imul_py (-2407575119/10000000000) (-601882701/2500000000) pt251.2 hd6.1 (by norm_num)) (imul_px (-58888089/10000000000) (58888089/10000000000) pt251.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860230201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469728543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (436005607/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (443493193/1250000000) := imul_nn (436005607/1250000000) (443493193/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-900253361/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-845332223/10000000000) := imul_px (-900253361/10000000000) (-845332223/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (235466191/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2641427407/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19598959/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (291528193/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (22138619765791669883/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (22138619765791669883/819200000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1983841/1048576) (1997471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (243/128) (6815/1048576) (by norm_num) hx7
  have hc7r : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578251137/5000000000) := cos_encl2 _ (243/128) (isub (-3279641337/10000000000) (-1578251137/5000000000) (imul_py (-321810579/1000000000) (-3218037821/10000000000) pt252.1 hd7.1 (by norm_num)) (imul_px (-61535547/10000000000) (61535547/10000000000) pt252.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (296529879/312500000) := sin_encl2 _ (243/128) (iadd (2361731337/2500000000) (296529879/312500000) (imul_nn (9467840753/10000000000) (9468040723/10000000000) pt252.2 hd7.1 (by norm_num)) (imul_nx (-4183081/2000000000) (4183081/2000000000) pt252.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1578251137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (296529879/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1097637469/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-260121309/2500000000) := imul_px (-1097637469/10000000000) (-260121309/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (24912097/80000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (793946099/2500000000) := imul_nn (24912097/80000000) (793946099/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1257024441/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1600942171/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3427595469/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1879420391/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp118 rp119 h1 h2
  have hx8r : (23657806419680856677/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (23657806419680856677/819200000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (245525/65536) (246443/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (7687/2048) (459/65536) (by norm_num) hx8
  have hc8r : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8145581999/10000000000) := cos_encl2 _ (7687/2048) (isub (-8226237013/10000000000) (-8145581999/10000000000) (imul_py (-4093004947/5000000000) (-4092904559/5000000000) pt253.1 hd8.1 (by norm_num)) (imul_nx (-40227119/10000000000) (40227119/10000000000) pt253.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5686152289/10000000000) := sin_encl2 _ (7687/2048) (iadd (-725119907/1250000000) (-5686152289/10000000000) (imul_py (-5743626209/10000000000) (-717935667/1250000000) pt253.2 hd8.1 (by norm_num)) (imul_nx (-57333047/10000000000) (57333047/10000000000) pt253.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8145581999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5686152289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1276977777/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-49763209/200000000) := imul_px (-1276977777/5000000000) (-49763209/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-360198523/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-868449869/5000000000) := imul_px (-360198523/2000000000) (-868449869/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1296931113/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-887218279/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (813301427/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (505485261/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (6249456004085881517/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (6249456004085881517/204800000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2821811/524288) (2829645/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5519/1024) (3917/524288) (by norm_num) hx9
  have hc9r : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6324818583/10000000000) := cos_encl2 _ (5519/1024) (isub (3104100203/5000000000) (6324818583/10000000000) (imul_nn (195825689/312500000) (6266596941/10000000000) pt254.1 hd9.1 (by norm_num)) (imul_nx (-29110821/5000000000) (29110821/5000000000) pt254.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3872947271/5000000000) := sin_encl2 _ (5519/1024) (iadd (-1567949717/2000000000) (-3872947271/5000000000) (imul_py (-7792930309/10000000000) (-3896356409/5000000000) pt254.2 hd9.1 (by norm_num)) (imul_px (-11704569/2500000000) (11704569/2500000000) pt254.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6324818583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3872947271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1773164577/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1837751773/10000000000) := imul_nn (1773164577/10000000000) (1837751773/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-91117313/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-110617771/500000000) := imul_px (-91117313/400000000) (-110617771/500000000) hp9 hs9 (by norm_num)
  have hS9 : (59529183/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (475266747/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-651329971/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-23801797/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp124 rp125 h1 h2
  have hx10r : (2619651060298261247/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (2619651060298261247/81920000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (294769/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1167/2048) (3983/524288) (by norm_num) hx10
  have hc10r : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4230471317/5000000000) := cos_encl2 _ (1167/2048) (isub (4189365389/5000000000) (4230471317/5000000000) (imul_nn (4209857609/5000000000) (4209979097/5000000000) pt255.1 hd10.1 (by norm_num)) (imul_px (-1024611/250000000) (1024611/250000000) pt255.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5458806667/10000000000) := sin_encl2 _ (1167/2048) (iadd (5330718653/10000000000) (5458806667/10000000000) (imul_nn (269734241/500000000) (10789681/20000000) pt255.2 hd10.1 (by norm_num)) (imul_px (-63966167/10000000000) (63966167/10000000000) pt255.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4230471317/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5458806667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (90141637/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (579240567/2500000000) := imul_nn (90141637/400000000) (579240567/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (286749699/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (747425531/5000000000) := imul_nn (286749699/2000000000) (747425531/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2729774389/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1633747881/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (195604631/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (652218343/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp127 rp128 h1 h2
  have hx11r : (13640427259308203309/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (13640427259308203309/409600000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1977503/1048576) (1994593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3879/2048) (8545/1048576) (by norm_num) hx11
  have hc11r : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549545409/5000000000) := cos_encl2 _ (3879/2048) (isub (-1626869103/5000000000) (-1549545409/5000000000) (imul_py (-3176467249/10000000000) (-127054471/400000000) pt256.1 hd11.1 (by norm_num)) (imul_px (-77270957/10000000000) (77270957/10000000000) pt256.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (475398841/500000000) := sin_encl2 _ (3879/2048) (iadd (4727945487/5000000000) (475398841/500000000) (imul_nn (9481776473/10000000000) (9482091321/10000000000) pt256.2 hd11.1 (by norm_num)) (imul_nx (-25885499/10000000000) (25885499/10000000000) pt256.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1549545409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (475398841/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-21112493/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-7894321/100000000) := imul_px (-21112493/250000000) (-7894321/100000000) hp11 hc11 (by norm_num)
  have hi11 : (2408701231/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (493554383/2000000000) := imul_nn (2408701231/10000000000) (493554383/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1885274669/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1239031831/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (638223951/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3772208601/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp130 rp131 h1 h2
  have hx12r : (28270782954627415751/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (28270782954627415751/819200000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3244611/1048576) (3261885/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3177/1024) (8637/1048576) (by norm_num) hx12
  have hc12r : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988820099/10000000000) := cos_encl2 _ (3177/1024) (isub (-9995591037/10000000000) (-9988820099/10000000000) (imul_py (-1998475011/2000000000) (-9992036081/10000000000) pt257.1 hd12.1 (by norm_num)) (imul_px (-1607991/5000000000) (1607991/5000000000) pt257.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472742691/10000000000) := sin_encl2 _ (3177/1024) (iadd (61623471/2000000000) (472742691/10000000000) (imul_nn (1952117/50000000) (195218323/5000000000) pt257.2 hd12.1 (by norm_num)) (imul_nx (-16461209/2000000000) (16461209/2000000000) pt257.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9988820099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (472742691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-617602889/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-484254169/2000000000) := imul_px (-617602889/2500000000) (-484254169/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (4667941/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (23367683/2000000000) := imul_nn (4667941/625000000) (23367683/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-585136887/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (56792817/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3265806811/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (486130877/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp133 rp134 h1 h2
  have hx13r : (29181428839829234823/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (29181428839829234823/819200000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4410165/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8631/2048) (8907/1048576) (by norm_num) hx13
  have hc13r : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-940438223/2000000000) := cos_encl2 _ (8631/2048) (isub (-4851613681/10000000000) (-940438223/2000000000) (imul_py (-4776988569/10000000000) (-4776816227/10000000000) pt258.1 hd13.1 (by norm_num)) (imul_nx (-9328139/1250000000) (9328139/1250000000) pt258.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8744342001/10000000000) := sin_encl2 _ (8631/2048) (iadd (-1765162807/2000000000) (-8744342001/10000000000) (imul_py (-2196309123/2500000000) (-1098114943/1250000000) pt258.2 hd13.1 (by norm_num)) (imul_nx (-40577543/10000000000) (40577543/10000000000) pt258.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-940438223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8744342001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-71642941/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-544470257/5000000000) := imul_px (-71642941/625000000) (-544470257/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-130329271/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-506256979/2500000000) := imul_px (-130329271/625000000) (-506256979/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1731423943/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1032147697/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (47221539/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18640191/100000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp136 rp137 h1 h2
  have hx14r : (375306940487776483/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (375306940487776483/10240000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5489043/1048576) (5507693/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10739/2048) (9325/1048576) (by norm_num) hx14
  have hc14r : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142902451/10000000000) := cos_encl2 _ (10739/2048) (isub (2494678371/5000000000) (5142902451/10000000000) (imul_nn (5066029429/10000000000) (1266557441/2500000000) pt259.1 hd14.1 (by norm_num)) (imul_nx (-76672687/10000000000) (76672687/10000000000) pt259.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2144070531/2500000000) := sin_encl2 _ (10739/2048) (iadd (-8666731147/10000000000) (-2144070531/2500000000) (imul_py (-8621677099/10000000000) (-2155334043/2500000000) pt259.2 hd14.1 (by norm_num)) (imul_px (-1407939/312500000) (1407939/312500000) pt259.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5142902451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2144070531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (110762591/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1165498137/10000000000) := imul_nn (110762591/1000000000) (1165498137/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1964077503/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-190391523/1000000000) := imul_px (-1964077503/10000000000) (-190391523/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-623798033/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3333761/250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-195884757/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3989613/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp139 rp140 h1 h2
  have hx15r : (30809487137929160167/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (30809487137929160167/819200000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3246983/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6351/1024) (4729/524288) (by norm_num) hx15
  have hc15r : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987242251/5000000000) := cos_encl2 _ (6351/1024) (isub (9959476231/10000000000) (4987242251/5000000000) (imul_nn (9966777639/10000000000) (4983591547/5000000000) pt260.1 hd15.1 (by norm_num)) (imul_nx (-228169/312500000) (228169/312500000) pt260.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719546599/10000000000) := sin_encl2 _ (6351/1024) (iadd (-899384557/10000000000) (-719546599/10000000000) (imul_py (-809482043/10000000000) (-809449113/10000000000) pt260.2 hd15.1 (by norm_num)) (imul_px (-44951257/5000000000) (44951257/5000000000) pt260.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4987242251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-719546599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1062837019/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (434880023/2000000000) := imul_nn (1062837019/5000000000) (434880023/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-49015613/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-76787247/5000000000) := imul_px (-49015613/2500000000) (-76787247/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (300375201/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (461550111/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-24490037/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-6045957/312500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp142 rp143 h1 h2
  have hx16r : (15771870946455652717/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (15771870946455652717/409600000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (845301/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (835/1024) (9739/1048576) (by norm_num) hx16
  have hc16r : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6923173669/10000000000) := cos_encl2 _ (835/1024) (isub (1696910837/2500000000) (6923173669/10000000000) (imul_nn (6855260661/10000000000) (1713889089/2500000000) pt261.1 hd16.1 (by norm_num)) (imul_px (-67617313/10000000000) (67617313/10000000000) pt261.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835968919/2500000000) := sin_encl2 _ (835/1024) (iadd (7216215123/10000000000) (1835968919/2500000000) (imul_nn (3639944197/5000000000) (1456040481/2000000000) pt261.2 hd16.1 (by norm_num)) (imul_px (-63673271/10000000000) (63673271/10000000000) pt261.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6923173669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1835968919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (279269837/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1455419137/10000000000) := imul_nn (279269837/2000000000) (1455419137/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1484514667/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1543860909/10000000000) := imul_nn (1484514667/10000000000) (1543860909/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (289822519/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (940792423/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (504913187/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (270078057/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp160 rp161 h1 h2
  have hx17r : (8058367053829218763/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (8058367053829218763/204800000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1728433/1048576) (1748047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3395/2048) (9807/1048576) (by norm_num) hx17
  have hc17r : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774879417/10000000000) := cos_encl2 _ (3395/2048) (isub (-240316233/2500000000) (-774879417/10000000000) (imul_py (-868091159/10000000000) (-86805319/1000000000) pt262.1 hd17.1 (by norm_num)) (imul_px (-93173773/10000000000) (93173773/10000000000) pt262.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246296077/1250000000) := sin_encl2 _ (3395/2048) (iadd (1244211867/1250000000) (1246296077/1250000000) (imul_nn (9961813919/10000000000) (9962249633/10000000000) pt262.2 hd17.1 (by norm_num)) (imul_nx (-8118983/10000000000) (8118983/10000000000) pt262.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-774879417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1246296077/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-195306157/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-76995151/5000000000) := imul_px (-195306157/10000000000) (-76995151/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (247259841/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (506435403/2500000000) := imul_nn (247259841/1250000000) (506435403/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2702919033/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (360917939/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (496598383/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3376131897/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp264 rp265 h1 h2
  have hx18r : (4110469936196745431/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (4110469936196745431/102400000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2560689/1048576) (2580815/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5021/2048) (10063/1048576) (by norm_num) hx18
  have hc18r : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-306058091/400000000) := cos_encl2 _ (5021/2048) (isub (-7773972173/10000000000) (-306058091/400000000) (imul_py (-1928222453/2500000000) (-1928133659/2500000000) pt263.1 hd18.1 (by norm_num)) (imul_px (-61082361/10000000000) (61082361/10000000000) pt263.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438870449/10000000000) := sin_encl2 _ (5021/2048) (iadd (1258107769/2000000000) (6438870449/10000000000) (imul_nn (6364558097/10000000000) (6364851197/10000000000) pt263.2 hd18.1 (by norm_num)) (imul_nx (-18504813/2500000000) (18504813/2500000000) pt263.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-306058091/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6438870449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1529510839/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-735895183/5000000000) := imul_px (-1529510839/10000000000) (-735895183/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (605006353/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (633416349/5000000000) := imul_nn (605006353/5000000000) (633416349/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (586704097/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (66793407/312500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3693004621/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (928592919/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-467553849/5000000000) (-504198833/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (801378509/156250000) (32255908329/5000000000) hT hI18 (by norm_num)
  have e3 := icmul (-13765597551/5000000000) (-6623056647/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (1426370111/625000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (37515391237/10000000000) := iadd (1426370111/625000000) (37515391237/10000000000) (iadd (25176558439/5000000000) (2560304713/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (63657117/39062500) (7424504647/2500000000) hT hS18 (by norm_num)
  have f2 := imul_py (-2031297011/10000000000) (-1586837923/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (5445057177/2500000000) (5700747141/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-4919928689/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (9949086891/10000000000) := isub (-4919928689/10000000000) (9949086891/10000000000) (isub (143064479/80000000) (31729315599/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (316204961/5000000000) (669160993/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (8402291599/5000000000) (17602046511/10000000000) hT hi18 (by norm_num)
  have hY := iadd (108981207/62500000) (1141950469/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-425036723/200000000) (-2044013549/1000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-277119653/5000000000) (-259963667/5000000000) hM hi18 (by norm_num)
  have hYI := isub (-1295744301/625000000) (-2485737023/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1933075103761/10000000000) (-1931165614723/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4339981079/2500000000) (19539184571/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (284227094689/10000000000) (295665932381/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (2100572899/10000000000) (2475287791/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (71581916897/2500000000) (74535305043/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2988539459/10000000000) (-319377117/1250000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-122444137457/5000000000) (-365114833/15625000) hw hi18 (by norm_num)
  have hZI := isub (230684953661/10000000000) (121166628989/5000000000) g3 g4 (by norm_num)
  have hPR2 : (15011909077/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (3772147263/1250000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6091005299/10000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (21436954531/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15011909077/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6091005299/10000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (9/16) (73/128) (3557/256) (1650439/8388608) (15011909077/10000000000) (6091005299/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp163 rp164 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt231.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt231.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt231.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt231.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3302335609/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1312532861/2000000000) := imul_px (-3302335609/5000000000) (-1312532861/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-134860879/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1310037833/10000000000) := imul_px (-134860879/1000000000) (-1310037833/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1697664391/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (687467139/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-134860879/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1310037833/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp166 rp167 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt232.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt232.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt232.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt232.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2405641159/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4753146141/10000000000) := imul_px (-2405641159/5000000000) (-4753146141/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (576704789/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2361814417/10000000000) := imul_nn (576704789/2500000000) (2361814417/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-11062137/78125000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-657905223/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (479105183/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (131472073/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp169 rp170 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt233.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt233.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt233.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt233.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4126942123/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2094382367/5000000000) := imul_nn (4126942123/10000000000) (2094382367/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (860486963/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1779721959/10000000000) := imul_nn (860486963/5000000000) (1779721959/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2710988587/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (179559643/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (669796073/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2831498543/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp172 rp173 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt234.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt234.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt234.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt234.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1875774923/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-368962327/1000000000) := imul_px (-1875774923/5000000000) (-368962327/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-282077481/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-67617873/500000000) := imul_px (-282077481/2000000000) (-67617873/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1040561259/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-408334491/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1268796887/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1479141083/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp175 rp176 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt235.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt235.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt235.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt235.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (685829747/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3488396793/10000000000) := imul_nn (685829747/2000000000) (3488396793/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-464115787/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-54641897/625000000) := imul_px (-464115787/5000000000) (-54641897/625000000) hp6 hs6 (by norm_num)
  have hS6 : (597146869/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2671727811/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (340565313/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (604870731/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp178 rp179 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt236.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt236.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt236.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt236.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1041872017/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-197037221/2000000000) := imul_px (-1041872017/10000000000) (-197037221/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3080163533/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (392620273/1250000000) := imul_nn (3080163533/10000000000) (392620273/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1346715459/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (843270853/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1710364423/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (749166583/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp181 rp182 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt237.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt237.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt237.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt237.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2536373933/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2471608873/10000000000) := imul_px (-2536373933/10000000000) (-2471608873/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-4344697/25000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1674861301/10000000000) := imul_px (-4344697/25000000) (-1674861301/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-594829237/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-785067167/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (841425023/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1035485807/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp184 rp185 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt238.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt238.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt238.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt238.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (171092689/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (354700377/2000000000) := imul_nn (171092689/1000000000) (354700377/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2264607823/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-550191743/2500000000) := imul_px (-2264607823/10000000000) (-550191743/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (8144819/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (494217359/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-581757777/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-64897679/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp187 rp188 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt239.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt239.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt239.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt239.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (22348849/100000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (287143649/1250000000) := imul_nn (22348849/100000000) (287143649/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (687056419/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (71700327/500000000) := imul_nn (687056419/5000000000) (71700327/500000000) hp10 hs10 (by norm_num)
  have hS10 : (689038329/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (328558391/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (792355061/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (652105591/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp190 rp191 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt240.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt240.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt240.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt240.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-394742829/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-736796279/10000000000) := imul_px (-394742829/5000000000) (-736796279/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (95077257/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (76070127/312500000) := imul_nn (95077257/400000000) (76070127/312500000) hp11 hs11 (by norm_num)
  have hS11 : (983333829/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2548787631/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1584643243/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1869227623/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp193 rp194 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt241.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt241.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt241.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt241.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1210680029/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-94900207/400000000) := imul_px (-1210680029/5000000000) (-94900207/400000000) hp12 hc12 (by norm_num)
  have hi12 : (112357987/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (155109703/10000000000) := imul_nn (112357987/10000000000) (155109703/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1136731/25000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (22035307/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3281644473/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3893564949/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp196 rp197 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt242.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt242.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt242.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt242.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1158355511/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-220210679/2000000000) := imul_px (-1158355511/10000000000) (-220210679/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1012598843/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-122846109/625000000) := imul_px (-1012598843/5000000000) (-122846109/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-1613047911/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-924770939/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1256446787/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (385605441/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp199 rp200 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt243.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt243.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt243.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt243.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1052795697/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1108870057/10000000000) := imul_nn (1052795697/10000000000) (1108870057/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1942566219/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1883981267/10000000000) := imul_px (-1942566219/10000000000) (-1883981267/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-280126107/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (92049559/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-85764929/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (22022969/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp202 rp203 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt244.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt244.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt244.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt244.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (519382053/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (531467917/2500000000) := imul_nn (519382053/2500000000) (531467917/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-114746941/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-37354931/2000000000) := imul_px (-114746941/5000000000) (-37354931/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (758637999/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1154985393/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-457806657/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-142728717/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp205 rp206 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt245.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt245.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt245.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt245.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1393023183/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (362676829/2500000000) := imul_nn (1393023183/10000000000) (362676829/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (178424879/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (742598063/5000000000) := imul_nn (178424879/1250000000) (742598063/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2910299181/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1880339051/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (255892859/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1342467409/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp208 rp209 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt246.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt246.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt246.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt246.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-77251771/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-114434093/10000000000) := imul_px (-77251771/5000000000) (-114434093/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1937893633/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1983925629/10000000000) := imul_nn (1937893633/10000000000) (1983925629/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2755795639/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3646244009/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2449679351/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1663196519/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1566745473/10000000000) (-232520257/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (34004850717/10000000000) (4619674511/1000000000) hT hI17 (by norm_num)
  have e3 := icmul (-1313280107/5000000000) (-1945379581/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (2981154503/1000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (10772191061/2500000000) := iadd (2981154503/1000000000) (10772191061/2500000000) (iadd (8109526311/2500000000) (1801365753/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19127078667/5000000000) (50638816029/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1429309509/10000000000) (-258364619/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (32944191761/10000000000) (33726735693/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (5560880117/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (19123933777/10000000000) := isub (5560880117/10000000000) (19123933777/10000000000) (isub (3928761581/1000000000) (26034062769/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (24138441/5000000000) (66388241/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (672514381/250000000) (3444079877/1250000000) hT hi17 (by norm_num)
  have hY := iadd (13474426061/5000000000) (27619027257/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2145735837/10000000000) (-397124857/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-213117011/2500000000) (-204387219/2500000000) hM hi17 (by norm_num)
  have hYI := isub (-1328186961/10000000000) (-92003923/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-124206543/500000000) (-2406005859/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1931232753397/10000000000) (-385864826679/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19520645141/10000000000) (5424976349/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (2207804573/1000000000) (29838230083/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (3782893393/10000000000) (4305099847/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (25860939123/10000000000) (3414332993/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-13410849/400000000) (-55845683/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-383142215503/10000000000) (-373882495409/10000000000) hw hi17 (by norm_num)
  have hZI := isub (46693403023/1250000000) (382918832771/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1612880071/1000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (3722713431/1250000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7760009653/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (541627009/250000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1612880071/1000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7760009653/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (73/128) (37/64) (56885/4096) (3334109/16777216) (1612880071/1000000000) (7760009653/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_H_c33
end EM

#print axioms EM.RB2_H_c33.tile0
#print axioms EM.RB2_H_c33.tile1
#print axioms EM.RB2_H_c33.tile2
#print axioms EM.RB2_H_c33.tile3
#print axioms EM.RB2_H_c33.tile4
#print axioms EM.RB2_H_c33.tile5
#print axioms EM.RB2_H_c33.tile6
#print axioms EM.RB2_H_c33.tile7
#print axioms EM.RB2_H_c33.tile8
#print axioms EM.RB2_H_c33.tile9
