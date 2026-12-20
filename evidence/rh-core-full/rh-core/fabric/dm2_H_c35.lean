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
namespace RB2_H_c35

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

theorem pt0 : ((-9832813567/10000000000) ≤ Real.cos (6809/2048) ∧ Real.cos (6809/2048) ≤ (-4916406783/5000000000)) ∧ ((-1820927611/10000000000) ≤ Real.sin (6809/2048) ∧ Real.sin (6809/2048) ≤ (-182092761/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 78 128 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1382107/2097152) :=
  rpow_hi 2 (by norm_num) (77/128) 77 128 (1382107/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2218083539/2500000000) ≤ Real.cos (1363/512) ∧ Real.cos (1363/512) ≤ (-1774466831/2000000000)) ∧ ((2306603923/5000000000) ≤ Real.sin (1363/512) ∧ Real.sin (1363/512) ≤ (4613207847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 78 128 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (8663667/16777216) :=
  rpow_hi 3 (by norm_num) (77/128) 77 128 (8663667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9335158779/10000000000) ≤ Real.cos (751/2048) ∧ Real.cos (751/2048) ≤ (466757939/500000000)) ∧ ((358536059/1000000000) ≤ Real.sin (751/2048) ∧ Real.sin (751/2048) ≤ (3585360591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 78 128 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (7286909/16777216) :=
  rpow_hi 4 (by norm_num) (77/128) 77 128 (7286909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 78 128 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3185781/8388608) :=
  rpow_hi 5 (by norm_num) (77/128) 77 128 (3185781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9564032519/10000000000) ≤ Real.cos (12261/2048) ∧ Real.cos (12261/2048) ≤ (239100813/250000000)) ∧ ((-2920493447/10000000000) ≤ Real.sin (12261/2048) ∧ Real.sin (12261/2048) ≤ (-1460246723/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 78 128 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2854851/8388608) :=
  rpow_hi 6 (by norm_num) (77/128) 77 128 (2854851/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1333772767/5000000000) ≤ Real.cos (1885/1024) ∧ Real.cos (1885/1024) ≤ (-2667545533/10000000000)) ∧ ((9637644983/10000000000) ≤ Real.sin (1885/1024) ∧ Real.sin (1885/1024) ≤ (1204705623/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 78 128 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2602021/8388608) :=
  rpow_hi 7 (by norm_num) (77/128) 77 128 (2602021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8526219381/10000000000) ≤ Real.cos (945/256) ∧ Real.cos (945/256) ≤ (-426310969/500000000)) ∧ ((-5225283063/10000000000) ≤ Real.sin (945/256) ∧ Real.sin (945/256) ≤ (-2612641531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 78 128 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1200591/4194304) :=
  rpow_hi 8 (by norm_num) (77/128) 77 128 (1200591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5743662673/10000000000) ≤ Real.cos (1363/256) ∧ Real.cos (1363/256) ≤ (2871831337/5000000000)) ∧ ((-8185984309/10000000000) ≤ Real.sin (1363/256) ∧ Real.sin (1363/256) ≤ (-2046496077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 78 128 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (4473873/16777216) :=
  rpow_hi 9 (by norm_num) (77/128) 77 128 (4473873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 78 128 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2099557/8388608) :=
  rpow_hi 10 (by norm_num) (77/128) 77 128 (2099557/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 78 128 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1982565/8388608) :=
  rpow_hi 11 (by norm_num) (77/128) 77 128 (1982565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-993646617/1000000000) ≤ Real.cos (6203/2048) ∧ Real.cos (6203/2048) ≤ (-9936466169/10000000000)) ∧ ((22509021/200000000) ≤ Real.sin (6203/2048) ∧ Real.sin (6203/2048) ≤ (1125451051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 78 128 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1881461/8388608) :=
  rpow_hi 12 (by norm_num) (77/128) 77 128 (1881461/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-5431677857/10000000000) ≤ Real.cos (8475/2048) ∧ Real.cos (8475/2048) ≤ (-169739933/312500000)) ∧ ((-8396241759/10000000000) ≤ Real.sin (8475/2048) ∧ Real.sin (8475/2048) ≤ (-4198120879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 78 128 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (896507/4194304) :=
  rpow_hi 13 (by norm_num) (77/128) 77 128 (896507/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((547236647/1250000000) ≤ Real.cos (10579/2048) ∧ Real.cos (10579/2048) ≤ (4377893177/10000000000)) ∧ ((-280961747/312500000) ≤ Real.sin (10579/2048) ∧ Real.sin (10579/2048) ≤ (-8990775903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 78 128 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (428709/2097152) :=
  rpow_hi 14 (by norm_num) (77/128) 77 128 (428709/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9870490307/10000000000) ≤ Real.cos (6269/1024) ∧ Real.cos (6269/1024) ≤ (2467622577/2500000000)) ∧ ((-802094303/5000000000) ≤ Real.sin (6269/1024) ∧ Real.sin (6269/1024) ≤ (-320837721/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 78 128 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1645121/8388608) :=
  rpow_hi 15 (by norm_num) (77/128) 77 128 (1645121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1760761681/2000000000) ≤ Real.cos (2711/1024) ∧ Real.cos (2711/1024) ≤ (-2200952101/2500000000)) ∧ ((296417131/625000000) ≤ Real.sin (2711/1024) ∧ Real.sin (2711/1024) ≤ (4742674097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((2350018329/2500000000) ≤ Real.cos (713/2048) ∧ Real.cos (713/2048) ≤ (9400073317/10000000000)) ∧ ((1705771207/5000000000) ≤ Real.sin (713/2048) ∧ Real.sin (713/2048) ≤ (682308483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4781263587/5000000000) ≤ Real.cos (3521/1024) ∧ Real.cos (3521/1024) ≤ (-9562527173/10000000000)) ∧ ((-2925418613/10000000000) ≤ Real.sin (3521/1024) ∧ Real.sin (3521/1024) ≤ (-731354653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((9492963/10000000) ≤ Real.cos (12213/2048) ∧ Real.cos (12213/2048) ≤ (9492963001/10000000000)) ∧ ((-3143827837/10000000000) ≤ Real.sin (12213/2048) ∧ Real.sin (12213/2048) ≤ (-785956959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((222757021/250000000) ≤ Real.cos (965/2048) ∧ Real.cos (965/2048) ≤ (8910280841/10000000000)) ∧ ((4539481837/10000000000) ≤ Real.sin (965/2048) ∧ Real.sin (965/2048) ≤ (2269740919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-136527269/625000000) ≤ Real.cos (917/512) ∧ Real.cos (917/512) ≤ (-2184436303/10000000000)) ∧ ((1951699137/2000000000) ≤ Real.sin (917/512) ∧ Real.sin (917/512) ≤ (4879247843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 40 64 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 39 64 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 40 64 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 39 64 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 40 64 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 39 64 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 40 64 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 39 64 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 40 64 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 39 64 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((34656573/1000000000) ≤ Real.cos (1573/1024) ∧ Real.cos (1573/1024) ≤ (346565731/10000000000)) ∧ ((1998798561/2000000000) ≤ Real.sin (1573/1024) ∧ Real.sin (1573/1024) ≤ (4996996403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 17 (by norm_num) (5/8) 40 64 (2855545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((17:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2984801/16777216) :=
  rpow_hi 17 (by norm_num) (39/64) 39 64 (2984801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1373965431/2000000000) ≤ Real.cos (149/64) ∧ Real.cos (149/64) ≤ (-3434913577/5000000000)) ∧ ((3633368783/5000000000) ≤ Real.sin (149/64) ∧ Real.sin (149/64) ≤ (7266737567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 18 (by norm_num) (5/8) 40 64 (1377667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((18:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (720657/4194304) :=
  rpow_hi 18 (by norm_num) (39/64) 39 64 (720657/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-498946313/500000000) ≤ Real.cos (6301/2048) ∧ Real.cos (6301/2048) ≤ (-9978926259/10000000000)) ∧ ((129773757/2000000000) ≤ Real.sin (6301/2048) ∧ Real.sin (6301/2048) ≤ (324434393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 19 (by norm_num) (5/8) 40 64 (2663781/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((19:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2789201/16777216) :=
  rpow_hi 19 (by norm_num) (39/64) 39 64 (2789201/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (79/128) 79 128 (5468873/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 78 128 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (79/128) 79 128 (8516213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 78 128 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (79/128) 79 128 (891345/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 78 128 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (79/128) 79 128 (3106663/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 78 128 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (79/128) 79 128 (86751/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 78 128 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (79/128) 79 128 (2524095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 78 128 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (79/128) 79 128 (36319/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 78 128 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (79/128) 79 128 (4322879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 78 128 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (79/128) 79 128 (4050719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 78 128 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (79/128) 79 128 (3819311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 78 128 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (79/128) 79 128 (3619615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 78 128 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (79/128) 79 128 (1722573/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 78 128 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (79/128) 79 128 (205695/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 78 128 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (79/128) 79 128 (385/2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 78 128 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 80 128 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((2:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (10937751/16777216) :=
  rpow_hi 2 (by norm_num) (79/128) 79 128 (10937751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 80 128 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((3:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4258109/8388608) :=
  rpow_hi 3 (by norm_num) (79/128) 79 128 (4258109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 80 128 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((4:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (7130765/16777216) :=
  rpow_hi 4 (by norm_num) (79/128) 79 128 (7130765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 80 128 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((5:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (6213331/16777216) :=
  rpow_hi 5 (by norm_num) (79/128) 79 128 (6213331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 80 128 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((6:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5552069/16777216) :=
  rpow_hi 6 (by norm_num) (79/128) 79 128 (5552069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 80 128 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((7:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5048195/16777216) :=
  rpow_hi 7 (by norm_num) (79/128) 79 128 (5048195/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 80 128 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((8:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4648837/16777216) :=
  rpow_hi 8 (by norm_num) (79/128) 79 128 (4648837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 80 128 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((9:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1080721/4194304) :=
  rpow_hi 9 (by norm_num) (79/128) 79 128 (1080721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 80 128 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((10:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1012681/4194304) :=
  rpow_hi 10 (by norm_num) (79/128) 79 128 (1012681/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 80 128 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((11:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (954829/4194304) :=
  rpow_hi 11 (by norm_num) (79/128) 79 128 (954829/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 80 128 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((12:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (904905/4194304) :=
  rpow_hi 12 (by norm_num) (79/128) 79 128 (904905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 80 128 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((13:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3445151/16777216) :=
  rpow_hi 13 (by norm_num) (79/128) 79 128 (3445151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 80 128 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((14:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3291125/16777216) :=
  rpow_hi 14 (by norm_num) (79/128) 79 128 (3291125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-981549729/1000000000) ≤ Real.cos (1707/512) ∧ Real.cos (1707/512) ≤ (-9815497289/10000000000)) ∧ ((-478017583/2500000000) ≤ Real.sin (1707/512) ∧ Real.sin (1707/512) ≤ (-1912070331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (77/128) 77 128 (11056851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 76 128 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-1787791229/2000000000) ≤ Real.cos (2741/1024) ∧ Real.cos (2741/1024) ≤ (-558684759/625000000)) ∧ ((4482751727/10000000000) ≤ Real.sin (2741/1024) ∧ Real.sin (2741/1024) ≤ (280171983/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (77/128) 77 128 (4331831/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 76 128 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((289652009/312500000) ≤ Real.cos (197/512) ∧ Real.cos (197/512) ≤ (9268864289/10000000000)) ∧ ((93835477/250000000) ≤ Real.sin (197/512) ∧ Real.sin (197/512) ≤ (3753419081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (77/128) 77 128 (910863/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 76 128 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-942966447/1000000000) ≤ Real.cos (7129/2048) ∧ Real.cos (7129/2048) ≤ (-9429664469/10000000000)) ∧ ((-3328877889/10000000000) ≤ Real.sin (7129/2048) ∧ Real.sin (7129/2048) ≤ (-52013717/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (77/128) 77 128 (6371557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 76 128 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((4815581819/5000000000) ≤ Real.cos (6155/1024) ∧ Real.cos (6155/1024) ≤ (9631163639/10000000000)) ∧ ((-134542623/500000000) ≤ Real.sin (6155/1024) ∧ Real.sin (6155/1024) ≤ (-2690852459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (77/128) 77 128 (5709697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 76 128 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-363920657/1250000000) ≤ Real.cos (1911/1024) ∧ Real.cos (1911/1024) ≤ (-582273051/2000000000)) ∧ ((4783407581/5000000000) ≤ Real.sin (1911/1024) ∧ Real.sin (1911/1024) ≤ (9566815163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (77/128) 77 128 (5204037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 76 128 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-8377505829/10000000000) ≤ Real.cos (7617/2048) ∧ Real.cos (7617/2048) ≤ (-2094376457/2500000000)) ∧ ((-5460530753/10000000000) ≤ Real.sin (7617/2048) ∧ Real.sin (7617/2048) ≤ (-85320793/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (77/128) 77 128 (4802359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 76 128 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((5977073481/10000000000) ≤ Real.cos (10963/2048) ∧ Real.cos (10963/2048) ≤ (2988536741/5000000000)) ∧ ((-2004285917/2500000000) ≤ Real.sin (10963/2048) ∧ Real.sin (10963/2048) ≤ (-8017143667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (77/128) 77 128 (1118467/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 76 128 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((4309635041/5000000000) ≤ Real.cos (1089/2048) ∧ Real.cos (1089/2048) ≤ (8619270083/10000000000)) ∧ ((253516189/500000000) ≤ Real.sin (1089/2048) ∧ Real.sin (1089/2048) ≤ (5070323781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (77/128) 77 128 (4199109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 76 128 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-2799056801/10000000000) ≤ Real.cos (1899/1024) ∧ Real.cos (1899/1024) ≤ (-3498821/12500000)) ∧ ((9600275049/10000000000) ≤ Real.sin (1899/1024) ∧ Real.sin (1899/1024) ≤ (192005501/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (77/128) 77 128 (3965125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 76 128 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (77/128) 77 128 (3762917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 76 128 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((-5141580339/10000000000) ≤ Real.cos (8545/2048) ∧ Real.cos (8545/2048) ≤ (-2570790169/5000000000)) ∧ ((-8576954683/10000000000) ≤ Real.sin (8545/2048) ∧ Real.sin (8545/2048) ≤ (-4288477341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (77/128) 77 128 (3586023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 76 128 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((4686892121/10000000000) ≤ Real.cos (5325/1024) ∧ Real.cos (5325/1024) ≤ (2343446061/5000000000)) ∧ ((-4416815659/5000000000) ≤ Real.sin (5325/1024) ∧ Real.sin (5325/1024) ≤ (-8833631317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (77/128) 77 128 (3429667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 76 128 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((396855561/400000000) ≤ Real.cos (12611/2048) ∧ Real.cos (12611/2048) ≤ (4960694513/5000000000)) ∧ ((-1251415123/10000000000) ≤ Real.sin (12611/2048) ∧ Real.sin (12611/2048) ≤ (-625707561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (77/128) 77 128 (3290237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 76 128 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((717897073/1000000000) ≤ Real.cos (1577/2048) ∧ Real.cos (1577/2048) ≤ (7178970731/10000000000)) ∧ ((6961492601/10000000000) ≤ Real.sin (1577/2048) ∧ Real.sin (1577/2048) ≤ (3480746301/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (77/128) 77 128 (3164945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 76 128 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((-400328163/10000000000) ≤ Real.cos (3299/2048) ∧ Real.cos (3299/2048) ≤ (-200164081/5000000000)) ∧ ((1998396731/2000000000) ≤ Real.sin (3299/2048) ∧ Real.sin (3299/2048) ≤ (1248997957/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (77/128) 77 128 (190725/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((17:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (97497/524288) :=
  rpow_hi 17 (by norm_num) (19/32) 76 128 (97497/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (39/64) 78 128 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((16:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1582475/8388608) :=
  rpow_hi 16 (by norm_num) (77/128) 77 128 (1582475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (39/64) 78 128 (746199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((17:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3051605/16777216) :=
  rpow_hi 17 (by norm_num) (77/128) 77 128 (3051605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt202 : ((-9797336209/10000000000) ≤ Real.cos (6847/2048) ∧ Real.cos (6847/2048) ≤ (-612333513/625000000)) ∧ ((-2003048483/10000000000) ≤ Real.sin (6847/2048) ∧ Real.sin (6847/2048) ≤ (-1001524241/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-1125191791/1250000000) ≤ Real.cos (5511/2048) ∧ Real.cos (5511/2048) ≤ (-9001534327/10000000000)) ∧ ((435572953/1000000000) ≤ Real.sin (5511/2048) ∧ Real.sin (5511/2048) ≤ (4355729531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((4598814643/5000000000) ≤ Real.cos (413/1024) ∧ Real.cos (413/1024) ≤ (9197629287/10000000000)) ∧ ((981186001/2500000000) ≤ Real.sin (413/1024) ∧ Real.sin (413/1024) ≤ (784948801/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((-935597493/1000000000) ≤ Real.cos (7173/2048) ∧ Real.cos (7173/2048) ≤ (-9355974929/10000000000)) ∧ ((-3530684513/10000000000) ≤ Real.sin (7173/2048) ∧ Real.sin (7173/2048) ≤ (-110333891/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((4845789781/5000000000) ≤ Real.cos (6179/1024) ∧ Real.cos (6179/1024) ≤ (9691579563/10000000000)) ∧ ((-2464403697/10000000000) ≤ Real.sin (6179/1024) ∧ Real.sin (6179/1024) ≤ (-154025231/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-3157941493/10000000000) ≤ Real.cos (3875/2048) ∧ Real.cos (3875/2048) ≤ (-789485373/2500000000)) ∧ ((2372069317/2500000000) ≤ Real.sin (3875/2048) ∧ Real.sin (3875/2048) ≤ (9488277269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-514067587/625000000) ≤ Real.cos (7673/2048) ∧ Real.cos (7673/2048) ≤ (-8225081391/10000000000)) ∧ ((-2843766697/5000000000) ≤ Real.sin (7673/2048) ∧ Real.sin (7673/2048) ≤ (-5687533393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((6209352241/10000000000) ≤ Real.cos (11023/2048) ∧ Real.cos (11023/2048) ≤ (3104676121/5000000000)) ∧ ((-1959654701/2500000000) ≤ Real.sin (11023/2048) ∧ Real.sin (11023/2048) ≤ (-7838618803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((1057731/1250000) ≤ Real.cos (1151/2048) ∧ Real.cos (1151/2048) ≤ (8461848001/10000000000)) ∧ ((5328895609/10000000000) ≤ Real.sin (1151/2048) ∧ Real.sin (1151/2048) ≤ (532889561/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-9988789913/10000000000) ≤ Real.cos (6337/2048) ∧ Real.cos (6337/2048) ≤ (-1248598739/1250000000)) ∧ ((473366761/10000000000) ≤ Real.sin (6337/2048) ∧ Real.sin (6337/2048) ≤ (236683381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-1212436871/2500000000) ≤ Real.cos (4307/1024) ∧ Real.cos (4307/1024) ≤ (-4849747483/10000000000)) ∧ ((-2186320387/2500000000) ≤ Real.sin (4307/1024) ∧ Real.sin (4307/1024) ≤ (-8745281547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((4994489391/10000000000) ≤ Real.cos (5361/1024) ∧ Real.cos (5361/1024) ≤ (312155587/625000000)) ∧ ((-8663433253/10000000000) ≤ Real.sin (5361/1024) ∧ Real.sin (5361/1024) ≤ (-2165858313/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((2489920907/2500000000) ≤ Real.cos (3171/512) ∧ Real.cos (3171/512) ≤ (9959683629/10000000000)) ∧ ((-448525923/5000000000) ≤ Real.sin (3171/512) ∧ Real.sin (3171/512) ≤ (-179410369/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((6919276899/10000000000) ≤ Real.cos (413/512) ∧ Real.cos (413/512) ≤ (69192769/100000000)) ∧ ((7219668079/10000000000) ≤ Real.sin (413/512) ∧ Real.sin (413/512) ≤ (90245851/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-775631913/10000000000) ≤ Real.cos (211/128) ∧ Real.cos (211/128) ≤ (-96953989/1250000000)) ∧ ((9969874379/10000000000) ≤ Real.sin (211/128) ∧ Real.sin (211/128) ≤ (498493719/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-7653509829/10000000000) ≤ Real.cos (2501/1024) ∧ Real.cos (2501/1024) ≤ (-1913377457/2500000000)) ∧ ((6436131393/10000000000) ≤ Real.sin (2501/1024) ∧ Real.sin (2501/1024) ≤ (3218065697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (77/128) 77 128 (368557/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((18:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1507899/8388608) :=
  rpow_hi 18 (by norm_num) (19/32) 76 128 (1507899/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((-9986855489/10000000000) ≤ Real.cos (6539/2048) ∧ Real.cos (6539/2048) ≤ (-156044617/156250000)) ∧ ((-256279853/5000000000) ≤ Real.sin (6539/2048) ∧ Real.sin (6539/2048) ≤ (-102511941/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (77/128) 77 128 (2854101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((19:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2920521/16777216) :=
  rpow_hi 19 (by norm_num) (19/32) 76 128 (2920521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((-1444590671/2000000000) ≤ Real.cos (3999/1024) ∧ Real.cos (3999/1024) ≤ (-3611476677/5000000000)) ∧ ((-6915847371/10000000000) ≤ Real.sin (3999/1024) ∧ Real.sin (3999/1024) ≤ (-691584737/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (2767379/16777216) ≤ (((20:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (77/128) 77 128 (2767379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((20:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (708229/4194304) :=
  rpow_hi 20 (by norm_num) (19/32) 76 128 (708229/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt227 : ((-51608203/400000000) ≤ Real.cos (4693/1024) ∧ Real.cos (4693/1024) ≤ (-645102537/5000000000)) ∧ ((-9916419257/10000000000) ≤ Real.sin (4693/1024) ∧ Real.sin (4693/1024) ≤ (-1239552407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp228 : (335917/2097152) ≤ (((21:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (77/128) 77 128 (335917/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((21:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1376013/8388608) :=
  rpow_hi 21 (by norm_num) (19/32) 76 128 (1376013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (39/64) 78 128 (2882623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((18:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2948461/16777216) :=
  rpow_hi 18 (by norm_num) (77/128) 77 128 (2948461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (39/64) 78 128 (697299/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((19:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1427053/8388608) :=
  rpow_hi 19 (by norm_num) (77/128) 77 128 (1427053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (79/128) 79 128 (3030761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 78 128 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 80 128 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((15:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3153925/16777216) :=
  rpow_hi 15 (by norm_num) (79/128) 79 128 (3153925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3242981793/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3219713883/5000000000) := imul_px (-3242981793/5000000000) (-3219713883/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1231093951/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-232541297/2000000000) := imul_px (-1231093951/10000000000) (-232541297/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1757018207/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1780286117/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1231093951/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-232541297/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4598918431/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4525206111/10000000000) := imul_px (-4598918431/10000000000) (-4525206111/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2328842843/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2415491869/10000000000) := imul_nn (2328842843/10000000000) (2415491869/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1084882017/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-964633877/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (274437223/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (156598173/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (999147467/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (508607873/1250000000) := imul_nn (999147467/2500000000) (508607873/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1503597033/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (31888969/200000000) := imul_nn (1503597033/10000000000) (31888969/200000000) hp4 hs4 (by norm_num)
  have hS4 : (2911707851/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3104229107/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (104053837/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1423616917/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1809862911/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3548956671/10000000000) := imul_px (-1809862911/5000000000) (-3548956671/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1227674879/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-70963073/625000000) := imul_px (-1227674879/10000000000) (-70963073/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-708017971/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-111181891/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (686835523/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (855912333/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1598794829/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (102089081/312500000) := imul_nn (1598794829/5000000000) (102089081/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-1033127129/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-470681223/5000000000) := imul_px (-1033127129/10000000000) (-470681223/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2489571687/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (705530757/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (340543917/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (38523111/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-433174243/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-31062029/400000000) := imul_px (-433174243/5000000000) (-31062029/400000000) hp7 hc7 (by norm_num)
  have hi7 : (366686219/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (600044973/2000000000) := imul_nn (366686219/1250000000) (600044973/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1623223201/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2045572303/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3274033669/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (754137417/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-49227103/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-119028091/500000000) := imul_px (-49227103/200000000) (-119028091/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-95600849/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-719045261/5000000000) := imul_px (-95600849/625000000) (-719045261/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-838131949/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-334989517/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (348884017/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2332596563/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (92140553/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1563314679/10000000000) := imul_nn (92140553/625000000) (1563314679/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-275642311/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1061834137/5000000000) := imul_px (-275642311/1250000000) (-1061834137/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (636116899/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (614162581/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-460718403/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (208928289/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2137318523/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (442610533/2000000000) := imul_nn (2137318523/10000000000) (442610533/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (574353623/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1236609717/10000000000) := imul_nn (574353623/5000000000) (1236609717/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1386717711/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3441377827/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (687988843/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (722769003/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-625569883/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-271244717/5000000000) := imul_px (-625569883/10000000000) (-271244717/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1118412893/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1149071867/5000000000) := imul_nn (1118412893/5000000000) (1149071867/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2147865539/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2898888393/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2924814629/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (187184087/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-446553547/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2181420039/10000000000) := imul_px (-446553547/2000000000) (-2181420039/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (211678003/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (144493863/5000000000) := imul_nn (211678003/10000000000) (144493863/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-21225549/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (358734177/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (392061579/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2016334733/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-297890201/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-553911113/5000000000) := imul_px (-297890201/2500000000) (-553911113/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-362884733/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-434849491/2500000000) := imul_px (-362884733/2000000000) (-434849491/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1276463/10000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-24397117/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1322068967/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1146635751/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (422581803/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (926989111/10000000000) := imul_nn (422581803/5000000000) (926989111/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1853535581/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-892434073/5000000000) := imul_px (-1853535581/10000000000) (-892434073/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-215649697/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (536635239/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-265733307/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (127100839/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (18893547/100000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (970703441/5000000000) := imul_nn (18893547/100000000) (970703441/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-17474053/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-273819393/10000000000) := imul_px (-17474053/500000000) (-273819393/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (729027653/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2478042121/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-440473837/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (234583963/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-246836227/2500000000) (-569552853/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-6108563437/5000000000) (1626624443/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (56680641/20000000) (2912110323/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (7567924359/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (31804799263/10000000000) := iadd (7567924359/5000000000) (31804799263/10000000000) (iadd (-6602235891/5000000000) (2683696033/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10100663893/5000000000) (1073934209/312500000) hT hS15 (by norm_num)
  have f2 := imul_nx (-11683381/1250000000) (351002589/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-52422159/100000000) (-821458179/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (5989404023/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (9925394409/2500000000) := isub (5989404023/2500000000) (9925394409/2500000000) (isub (19850325197/10000000000) (4307420217/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-154705861/2000000000) (-738029179/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-4846660677/10000000000) (-3793762341/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-2810094991/5000000000) (-28323697/62500000) u1 u2 (by norm_num)
  have v1 := imul_nn (26176972467/10000000000) (841367161/312500000) hT hr15 (by norm_num)
  have v2 := imul_nx (1069607/100000000) (3481159/250000000) hM hi15 (by norm_num)
  have hYI := isub (26037726107/10000000000) (6704197113/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1925687723161/10000000000) (-1921954691409/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (28142929077/10000000000) (30336608887/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-373854339833/10000000000) (-18156270647/500000000) hw hr15 (by norm_num)
  have g2 := imul_px (-66262939/625000000) (-30824319/400000000) hwi hi15 (by norm_num)
  have hZ := iadd (-374914546857/10000000000) (-72779204183/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1329299383/2500000000) (5889570127/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (52626846697/10000000000) (4206196167/625000000) hw hi15 (by norm_num)
  have hZI := isub (-3099097057/500000000) (-4673727657/1000000000) g3 g4 (by norm_num)
  have hPR2 : (3829721471/2500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (16296624847/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2551219437/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (26423063047/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3829721471/2500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2551219437/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (77/128) (39/64) (14201/1024) (1645121/8388608) (3829721471/2500000000) (2551219437/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-40380041/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-39878513/62500000) := imul_px (-40380041/62500000) (-39878513/62500000) hp2 hc2 (by norm_num)
  have hi2 : (-1167241261/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-17103227/156250000) := imul_px (-1167241261/10000000000) (-17103227/156250000) hp2 hs2 (by norm_num)
  have hS2 : (22119959/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (22621487/62500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1167241261/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-17103227/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt45.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4525413191/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2206415971/5000000000) := imul_px (-4525413191/10000000000) (-2206415971/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1176939143/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (615405513/2500000000) := imul_nn (1176939143/5000000000) (615405513/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-986219751/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-396697011/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (47465481/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (341753881/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt48.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1969303399/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4052544649/10000000000) := imul_nn (1969303399/5000000000) (4052544649/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1397221007/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1503690573/10000000000) := imul_nn (1397221007/10000000000) (1503690573/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2952387047/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3259150627/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (161491127/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2870706097/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-719594247/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3485514913/10000000000) := imul_px (-719594247/2000000000) (-3485514913/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1135501661/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-103237971/1000000000) := imul_px (-1135501661/10000000000) (-103237971/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-161396047/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-113182143/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1448356371/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1838326387/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt54.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt54.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt54.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt54.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (385679877/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (319829677/1000000000) := imul_nn (385679877/1250000000) (319829677/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-218567811/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-49455163/500000000) := imul_px (-218567811/2000000000) (-49455163/500000000) hp6 hs6 (by norm_num)
  have hS6 : (609963707/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (742983121/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (88879329/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (849223127/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt57.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt57.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt57.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt57.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-776640139/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-679302879/10000000000) := imul_px (-776640139/10000000000) (-679302879/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2866214407/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (185872299/625000000) := imul_nn (2866214407/10000000000) (185872299/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1663214689/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (458525921/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3221731723/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3823179911/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt60.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2460008021/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2343522189/10000000000) := imul_px (-2460008021/10000000000) (-2343522189/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-17989199/125000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1327678721/10000000000) := imul_px (-17989199/125000000) (-1327678721/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-199198333/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-6361573/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1782595803/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (249550119/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt63.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (42605123/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1475113773/10000000000) := imul_nn (42605123/312500000) (1475113773/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1104662453/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1046883467/5000000000) := imul_px (-1104662453/5000000000) (-1046883467/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (141642651/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1424221189/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-426729103/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (25108391/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt66.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (83853817/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2207335003/10000000000) := imul_nn (83853817/400000000) (2207335003/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1044225179/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (28730591/250000000) := imul_nn (1044225179/10000000000) (28730591/250000000) hp10 hs10 (by norm_num)
  have hS10 : (2662916029/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (113486131/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (154374019/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (193869737/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp70 rp71 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-271290249/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-113355349/2500000000) := imul_px (-271290249/5000000000) (-113355349/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (108613317/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (567888791/2500000000) := imul_nn (108613317/500000000) (567888791/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2120335531/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (794533699/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (174360151/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (191125653/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp73 rp74 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt72.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt72.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt72.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt72.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2181758179/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2088290887/10000000000) := imul_px (-2181758179/10000000000) (-2088290887/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (2723041/100000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (177369673/5000000000) := imul_nn (2723041/100000000) (177369673/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-7677831/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1089843909/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (765516629/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2088626203/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp76 rp77 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt75.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt75.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt75.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt75.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-612825221/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-280361129/2500000000) := imul_px (-612825221/5000000000) (-280361129/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1739950087/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-408117371/2500000000) := imul_px (-1739950087/10000000000) (-408117371/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-128707309/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-31600607/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1322116429/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1272391461/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp79 rp80 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt78.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt78.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (375021787/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (845763507/10000000000) := imul_nn (375021787/5000000000) (845763507/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-230496093/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1741885413/10000000000) := imul_px (-230496093/1250000000) (-1741885413/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-134257379/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (8141629/100000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-104370463/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (802897509/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp82 rp83 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt81.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt81.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt81.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt81.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1798217829/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1889819057/10000000000) := imul_nn (1798217829/10000000000) (1889819057/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-81879457/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-2617/80000) := imul_px (-81879457/2000000000) (-2617/80000) hp15 hs15 (by norm_num)
  have hS15 : (1261188313/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2703981957/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-582031/6250000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (475772509/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt84.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt84.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt84.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt84.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1334755537/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1437410541/10000000000) := imul_nn (1334755537/10000000000) (1437410541/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1109485047/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (151322093/1250000000) := imul_nn (1109485047/10000000000) (151322093/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (51918877/200000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2070696249/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (178235447/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1686349253/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp88 rp89 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt87.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt87.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt87.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt87.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (13431459/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (95223781/10000000000) := imul_nn (13431459/5000000000) (95223781/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (339919653/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1779175321/10000000000) := imul_nn (339919653/2000000000) (1779175321/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (163925423/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4236616279/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (117364607/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1732762287/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp91 rp92 h1 h2
  have hx18r : (2560508081025431561/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (2560508081025431561/64000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (151311/65536) (153841/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (1265/65536) (by norm_num) hx18
  have hc18r : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53826257/80000000) := cos_encl2 _ (149/64) (isub (-7010092399/10000000000) (-53826257/80000000) (imul_py (-1373965431/2000000000) (-6868547369/10000000000) pt90.1 hd18.1 (by norm_num)) (imul_px (-35066311/2500000000) (35066311/2500000000) pt90.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (14798683/20000000) := sin_encl2 _ (149/64) (iadd (7132779907/10000000000) (14798683/20000000) (imul_nn (45408649/62500000) (7266737567/10000000000) pt90.2 hd18.1 (by norm_num)) (imul_nx (-132603933/10000000000) (132603933/10000000000) pt90.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-53826257/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (14798683/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-602230091/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-69061907/625000000) := imul_px (-602230091/5000000000) (-69061907/625000000) hp18 hc18 (by norm_num)
  have hi18 : (1171421467/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1271340191/10000000000) := imul_nn (1171421467/10000000000) (1271340191/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (709173293/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3131625767/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3049255179/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (947372953/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp94 rp95 h1 h2
  have hx19r : (20867239045345891413/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (83548456033873159/2048000000000000) := imul_nn (20867239045345891413/512000000000000000) (83548456033873159/2048000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3205717/1048576) (3246507/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6301/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2491104519/2500000000) := cos_encl2 _ (6301/2048) (isub (-1951474/1953125) (-2491104519/2500000000) (imul_py (-498946313/500000000) (-1247129837/1250000000) pt93.1 hd19.1 (by norm_num)) (imul_px (-631031/500000000) (631031/500000000) pt93.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (33718431/400000000) := sin_encl2 _ (6301/2048) (iadd (454654059/10000000000) (33718431/400000000) (imul_nn (10136657/156250000) (324434393/5000000000) pt93.2 hd19.1 (by norm_num)) (imul_nx (-194091989/10000000000) (194091989/10000000000) pt93.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2491104519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (33718431/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1661088023/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-98880483/625000000) := imul_px (-1661088023/10000000000) (-98880483/625000000) hp19 hc19 (by norm_num)
  have hi19 : (18046779/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (140141669/10000000000) := imul_nn (18046779/2500000000) (140141669/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-242741437/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1549538039/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (624288459/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2438503217/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-605288297/10000000000) (47410437/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (10801592551/2500000000) (6757082889/1000000000) hT hI19 (by norm_num)
  have e3 := icmul (-31560672437/10000000000) (-1878729177/625000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1104040947/1000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (9401495733/2500000000) := iadd (1104040947/1000000000) (9401495733/2500000000) (iadd (42601081907/10000000000) (16916412441/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3363177869/10000000000) (10734409633/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1905080639/10000000000) (-58527043/500000000) hM hI19 (by norm_num)
  have f3 := icmul (342888801/2500000000) (2662691711/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-60691609/125000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (22002344701/10000000000) := isub (-60691609/125000000) (22002344701/10000000000) (isub (-2192637009/10000000000) (4674779981/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (296641449/5000000000) (648862509/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (249799849/2500000000) (1941660087/10000000000) hT hi19 (by norm_num)
  have hY := iadd (796241147/5000000000) (647630649/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5753585529/2500000000) (-21898936969/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-1368571/250000000) (-3383771/1250000000) hM hi19 (by norm_num)
  have hYI := isub (-5746817987/2500000000) (-21844194129/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-384409248829/2000000000) (-1918238563537/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3784866333/1250000000) (8659362793/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (151741084537/5000000000) (319268799581/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (54643717/2500000000) (242707511/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (151850371971/5000000000) (319754214603/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5753585529/10000000000) (-2395196231/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-5387175371/2000000000) (-1384721097/1000000000) hw hi19 (by norm_num)
  have hZI := isub (8093625441/10000000000) (22145484393/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5538584489/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (38212172551/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6102266701/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (33593109993/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5538584489/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6102266701/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (39/64) (5/8) (28375/2048) (2789201/16777216) (5538584489/5000000000) (6102266701/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6450935289/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6404651073/10000000000) := imul_px (-6450935289/10000000000) (-6404651073/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1224445267/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1156427187/10000000000) := imul_px (-1224445267/10000000000) (-1156427187/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3549064711/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3595348927/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1224445267/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1156427187/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp98 rp99 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4559615383/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4486533121/10000000000) := imul_px (-4559615383/10000000000) (-4486533121/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1154470127/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2394848713/10000000000) := imul_nn (1154470127/5000000000) (2394848713/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-63159417/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-445592097/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1084494987/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (619210763/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (123548081/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3144557/7812500) := imul_nn (123548081/312500000) (3144557/7812500) hp4 hc4 (by norm_num)
  have hi4 : (743700141/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2464489/15625000) := imul_nn (743700141/5000000000) (2464489/15625000) hp4 hs4 (by norm_num)
  have hS4 : (36787349/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1566924383/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2571895269/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1407847243/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp102 rp103 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3574497159/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3504612367/10000000000) := imul_px (-3574497159/10000000000) (-3504612367/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1212335017/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-560611101/5000000000) := imul_px (-1212335017/10000000000) (-560611101/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-631509239/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-370763601/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (339890063/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (423618071/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp104 rp105 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (98535663/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3221439571/10000000000) := imul_nn (98535663/312500000) (3221439571/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1018766093/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-185655387/2000000000) := imul_px (-1018766093/10000000000) (-185655387/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2521631977/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (285067597/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (340794159/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (766195349/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp106 rp107 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-853277617/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-764834411/10000000000) := imul_px (-853277617/10000000000) (-764834411/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (722307583/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (147747977/500000000) := imul_nn (722307583/2500000000) (147747977/500000000) hp7 hs7 (by norm_num)
  have hS7 : (41708859/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2085841559/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3230024491/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3721154889/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp108 rp109 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2421691999/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2342200539/10000000000) := imul_px (-2421691999/10000000000) (-2342200539/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1504964847/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1414916583/10000000000) := imul_px (-1504964847/10000000000) (-1414916583/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-753337639/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-12817949/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (431264911/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1153119153/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (724578951/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (768354111/5000000000) := imul_nn (724578951/5000000000) (768354111/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2167608667/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2087524549/10000000000) := imul_px (-2167608667/10000000000) (-2087524549/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (695820263/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (640174621/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-442549023/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (218713757/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2099213929/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2173598259/10000000000) := imul_nn (2099213929/10000000000) (2173598259/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (225645567/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1214563381/10000000000) := imul_nn (225645567/2000000000) (1214563381/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (174689637/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3453947501/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (171419703/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (716638569/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp114 rp115 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2455839/40000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-532421233/10000000000) := imul_px (-2455839/40000000) (-532421233/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (54882799/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (281936477/1250000000) := imul_nn (54882799/250000000) (281936477/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1090537221/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (730381567/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (720247693/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1844384477/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp116 rp117 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1094920253/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1069739709/5000000000) := imul_px (-1094920253/5000000000) (-1069739709/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (10380411/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (283431643/10000000000) := imul_nn (10380411/500000000) (283431643/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-547879/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (15640937/200000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (193037437/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3972200597/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp118 rp119 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-583960583/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1085843727/10000000000) := imul_px (-583960583/5000000000) (-1085843727/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-889213457/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1704889397/10000000000) := imul_px (-889213457/5000000000) (-1704889397/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-117668723/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-303796877/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (655086039/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2834139/12500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp120 rp121 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (51744803/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2270181/25000000) := imul_nn (51744803/625000000) (2270181/25000000) hp14 hc14 (by norm_num)
  have hi14 : (-226963899/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-437111347/2500000000) := imul_px (-226963899/1250000000) (-437111347/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-174385191/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (604275523/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-252769557/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (129716453/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp122 rp123 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (924900861/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1900764837/10000000000) := imul_nn (924900861/5000000000) (1900764837/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-34216491/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-6702177/250000000) := imul_px (-34216491/1000000000) (-6702177/250000000) hp15 hs15 (by norm_num)
  have hS15 : (75051567/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (62626009/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-105963003/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (62694683/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-978531391/10000000000) (-574613559/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-5878049241/5000000000) (3477840599/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (2774702583/1000000000) (5702294511/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (15012395957/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (6282939919/2000000000) := iadd (15012395957/10000000000) (6282939919/2000000000) (iadd (-12734629873/10000000000) (18145169/62500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10398379949/5000000000) (4342538837/1250000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-97960443/10000000000) (66226877/2000000000) hM hI15 (by norm_num)
  have f3 := icmul (-102649473/200000000) (-20106531/50000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (24486931713/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (39970744789/10000000000) := isub (24486931713/10000000000) (39970744789/10000000000) (isub (20465625513/10000000000) (34838271139/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-148497253/2000000000) (-708127221/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-4745199109/10000000000) (-3714341257/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-2743842687/5000000000) (-2211234239/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25628966729/10000000000) (6590029651/2500000000) hT hr15 (by norm_num)
  have v2 := imul_nx (20525417/2000000000) (16707271/1250000000) hM hi15 (by norm_num)
  have hYI := isub (25495308561/10000000000) (26257491519/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1925670633317/10000000000) (-384387520313/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1212310791/400000000) (16251754761/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-183012351373/5000000000) (-71104069699/2000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-556078021/5000000000) (-16250243/200000000) hwi hi15 (by norm_num)
  have hZ := iadd (-91784214697/2500000000) (-71266572129/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5606336471/10000000000) (3089076399/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (25762331977/5000000000) (32944845947/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-60283355423/10000000000) (-11336627789/2500000000) g3 g4 (by norm_num)
  have hPR2 : (759199049/500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (32178915279/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5511639211/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (3371395681/1250000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (759199049/500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5511639211/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (39/64) (79/128) (14201/1024) (3221363/16777216) (759199049/500000000) (5511639211/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp124 rp125 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1283219293/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6370062343/10000000000) := imul_px (-1283219293/2000000000) (-6370062343/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-608916273/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-287545457/2500000000) := imul_px (-608916273/5000000000) (-287545457/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (716780707/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3629937657/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-608916273/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-287545457/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp126 rp127 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-90412967/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2224094961/5000000000) := imul_px (-90412967/200000000) (-2224094961/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (572301847/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2374382041/10000000000) := imul_nn (572301847/2500000000) (2374382041/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-187348963/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-163650453/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (535687421/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1224200213/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp128 rp129 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3910951377/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (159267013/400000000) := imul_nn (3910951377/10000000000) (159267013/400000000) hp4 hc4 (by norm_num)
  have hi4 : (36784453/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1560282583/10000000000) := imul_nn (36784453/250000000) (1560282583/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1487103281/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (158171153/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1271376481/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (696120699/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3529833761/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1730411261/5000000000) := imul_px (-3529833761/10000000000) (-1730411261/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-149648359/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-553606311/5000000000) := imul_px (-149648359/1250000000) (-553606311/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-555627199/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-148699731/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (134556609/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (838635087/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp132 rp133 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3109310673/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (79416491/250000000) := imul_nn (3109310673/10000000000) (79416491/250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1004604637/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-228843333/2500000000) := imul_px (-1004604637/10000000000) (-228843333/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1276841737/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1439630089/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (340961453/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (380948421/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp134 rp135 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-840403689/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-376647529/5000000000) := imul_px (-840403689/10000000000) (-376647529/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1422819697/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (582075247/2000000000) := imul_nn (1422819697/5000000000) (582075247/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (342655957/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6643641/31250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3186600847/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3672273077/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp136 rp137 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-595666993/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2304456949/10000000000) := imul_px (-595666993/2500000000) (-2304456949/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-92544581/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1392115789/10000000000) := imul_px (-92544581/625000000) (-1392115789/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-669388187/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-178491829/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1705887551/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (285019661/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp138 rp139 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2279191/16000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1510554281/10000000000) := imul_nn (2279191/16000000) (1510554281/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2130717141/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2051996523/10000000000) := imul_px (-2130717141/10000000000) (-2051996523/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (188776547/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (333015613/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-42482959/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (45632153/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp140 rp141 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1030894369/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2134846909/10000000000) := imul_nn (1030894369/5000000000) (2134846909/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (277028393/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1192909899/10000000000) := imul_nn (277028393/2500000000) (1192909899/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1408447463/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3466909361/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (341641991/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (177633833/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp142 rp143 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-602565127/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-522539971/10000000000) := imul_px (-602565127/10000000000) (-522539971/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (538642233/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2213631617/10000000000) := imul_nn (538642233/2500000000) (2213631617/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2214329799/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (294436939/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1418926457/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3634702281/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp144 rp145 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-33558407/156250000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-104917281/500000000) := imul_px (-33558407/156250000) (-104917281/500000000) hp12 hc12 (by norm_num)
  have hi12 : (25452091/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (277982311/10000000000) := imul_nn (25452091/1250000000) (277982311/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (66591751/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (84602377/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1520734821/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (244542787/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp146 rp147 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-572375187/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1064301437/10000000000) := imul_px (-572375187/5000000000) (-1064301437/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1743144087/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-835532863/5000000000) := imul_px (-1743144087/10000000000) (-835532863/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1078158623/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-218277667/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (259665111/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1120809433/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp148 rp149 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (202755443/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (444770963/5000000000) := imul_nn (202755443/2500000000) (444770963/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1778659093/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1712765333/10000000000) := imul_px (-1778659093/10000000000) (-1712765333/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-267136851/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (671264259/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-240166769/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (528853533/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-5139367/200000000) (51131663/5000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-666134431/1000000000) (7334227561/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (1419288101/1250000000) (3113396741/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1108998037/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (19890077851/10000000000) := iadd (1108998037/2500000000) (19890077851/10000000000) (iadd (-345915633/500000000) (7436490887/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3704697677/10000000000) (4654601437/5000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-6326617/312500000) (183877683/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-12450613651/5000000000) (-11989357331/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (10045069651/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (6721266/1953125) := isub (10045069651/5000000000) (6721266/1953125) (isub (-6075899/15625000) (4755827309/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-340527769/10000000000) (-76033291/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-24666736113/10000000000) (-5932582559/2500000000) hT hi14 (by norm_num)
  have hY := iadd (-12503631941/5000000000) (-120172317/50000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1123669081/1000000000) (12336313371/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (642286999/10000000000) (136178587/2000000000) hM hi14 (by norm_num)
  have hYI := isub (84446383/80000000) (2923506593/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-192565232277/1000000000) (-1921919291019/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (32472610473/10000000000) (34670410157/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-171294847601/10000000000) (-19483979863/1250000000) hw hr14 (by norm_num)
  have g2 := imul_px (-6166684029/10000000000) (-5561796149/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-17746153163/1000000000) (-161433635053/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (164599963/625000000) (3084078343/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (41147459181/1250000000) (171253950693/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-169937150989/5000000000) (-65219119021/2000000000) g3 g4 (by norm_num)
  have hPR2 : (15396905207/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (15716397649/5000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6110032397/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (1087757511/400000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15396905207/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6110032397/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (79/128) (5/8) (14201/1024) (3291125/16777216) (15396905207/10000000000) (6110032397/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp151 rp152 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt150.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt150.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt150.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt150.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3254910023/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6462873693/10000000000) := imul_px (-3254910023/5000000000) (-6462873693/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1297210921/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1230042081/10000000000) := imul_px (-1297210921/10000000000) (-1230042081/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1745089977/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3537126307/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1297210921/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1230042081/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp154 rp155 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt153.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt153.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt153.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt153.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-46730857/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-574847947/1250000000) := imul_px (-46730857/100000000) (-574847947/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2280670467/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2369252431/10000000000) := imul_nn (2280670467/10000000000) (2369252431/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-591452873/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1061657269/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (491729773/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (22784207/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp157 rp158 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt156.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt156.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt156.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt156.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2005206967/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2042485263/5000000000) := imul_nn (2005206967/5000000000) (2042485263/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1592658313/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1685902523/10000000000) := imul_nn (1592658313/10000000000) (1685902523/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (706877047/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3023313257/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2576117859/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2825112873/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp160 rp161 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt159.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt159.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt159.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt159.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3640105437/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1783733631/5000000000) := imul_px (-3640105437/10000000000) (-1783733631/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1318871687/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1225981977/10000000000) := imul_px (-1318871687/10000000000) (-1225981977/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-812597249/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-108830801/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (314311543/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (99945681/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp163 rp164 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt162.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt162.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt162.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt162.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3266603717/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (83374183/250000000) := imul_nn (3266603717/10000000000) (83374183/250000000) hp6 hc6 (by norm_num)
  have hi6 : (-7563931/78125000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-219184319/2500000000) := imul_px (-7563931/78125000) (-219184319/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (613501617/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (558162663/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (72265751/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (36119681/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt165.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt165.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt165.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt165.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-955789623/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-216169731/2500000000) := imul_px (-955789623/10000000000) (-216169731/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (591115123/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1512388661/5000000000) := imul_nn (591115123/2000000000) (1512388661/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (299643369/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1926134391/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3244638619/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1873585471/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp169 rp170 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt168.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt168.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt168.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt168.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-491887009/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-475193881/2000000000) := imul_px (-491887009/2000000000) (-475193881/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-324526229/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1529442351/10000000000) := imul_px (-324526229/2000000000) (-1529442351/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-4806091/50000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-224917507/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (811003737/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2217728591/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp172 rp173 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt171.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt171.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt171.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt171.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1562320927/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1653380897/10000000000) := imul_nn (1562320927/10000000000) (1653380897/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2198690651/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2114257673/10000000000) := imul_px (-2198690651/10000000000) (-2114257673/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (601102727/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1203545883/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-576683177/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (51735459/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp175 rp176 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt174.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt174.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt174.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt174.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2137582871/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (443249997/2000000000) := imul_nn (2137582871/10000000000) (443249997/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1235820393/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1325733563/10000000000) := imul_nn (1235820393/10000000000) (1325733563/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1369342799/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (854948967/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (10299019/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1429204481/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp178 rp179 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt177.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt177.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt177.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt177.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-711069931/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-625100357/10000000000) := imul_px (-711069931/10000000000) (-625100357/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (451608069/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1161316497/5000000000) := imul_nn (451608069/2000000000) (1161316497/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2027615667/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2794695511/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2917177561/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (150073499/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp181 rp182 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt180.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt180.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt180.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt180.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2282518539/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2232442693/10000000000) := imul_px (-2282518539/10000000000) (-2232442693/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (5707271/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (110158389/5000000000) := imul_nn (5707271/400000000) (110158389/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-31862859/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (281126409/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (382482417/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3972154253/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp184 rp185 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt183.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt183.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt183.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt183.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-576656683/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-533683691/5000000000) := imul_px (-576656683/5000000000) (-533683691/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1889614167/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-453536477/2500000000) := imul_px (-1889614167/10000000000) (-453536477/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-704108119/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-126278641/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1170245169/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (431601669/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp187 rp188 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (468465664223161979/12800000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2717195/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5325/1024) (9205/524288) (by norm_num) hx14
  have hc14r : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841985461/10000000000) := cos_encl2 _ (5325/1024) (isub (2265538203/5000000000) (4841985461/10000000000) (imul_nn (937233949/2000000000) (2343446061/5000000000) pt186.1 hd14.1 (by norm_num)) (imul_nx (-155093339/10000000000) (155093339/10000000000) pt186.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749981377/10000000000) := sin_encl2 _ (5325/1024) (iadd (-8915919759/10000000000) (-8749981377/10000000000) (imul_py (-4416815659/5000000000) (-4416134909/5000000000) pt186.2 hd14.1 (by norm_num)) (imul_px (-82288441/10000000000) (82288441/10000000000) pt186.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841985461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749981377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (46313057/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (505219627/5000000000) := imul_nn (46313057/500000000) (505219627/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1860599413/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1788706921/10000000000) := imul_px (-1860599413/10000000000) (-1788706921/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-240977549/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (50532469/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-172588561/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (23081339/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp190 rp191 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6475665/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12611/2048) (18833/1048576) (by norm_num) hx15
  have hc15r : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242983141/1250000000) := cos_encl2 _ (12611/2048) (isub (1979462539/2000000000) (1242983141/1250000000) (imul_nn (9919788797/10000000000) (4960694513/5000000000) pt189.1 hd15.1 (by norm_num)) (imul_nx (-11238051/5000000000) (11238051/5000000000) pt189.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268254923/2500000000) := sin_encl2 _ (12611/2048) (iadd (-1429608711/10000000000) (-268254923/2500000000) (imul_py (-1251415123/10000000000) (-7820083/62500000) pt189.2 hd15.1 (by norm_num)) (imul_px (-44548397/2500000000) (44548397/2500000000) pt189.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1242983141/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-268254923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (970497859/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (497956477/2500000000) := imul_nn (970497859/5000000000) (497956477/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-286360649/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-52608387/2500000000) := imul_px (-286360649/10000000000) (-52608387/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (72952031/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1248575299/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-976714893/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (39716969/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp193 rp194 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (19686766222256897621/512000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (197027/262144) (206685/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1577/2048) (4829/262144) (by norm_num) hx16
  have hc16r : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (913401199/1250000000) := cos_encl2 _ (1577/2048) (isub (3524756907/5000000000) (913401199/1250000000) (imul_nn (287110107/400000000) (7178970731/10000000000) pt192.1 hd16.1 (by norm_num)) (imul_px (-128238861/10000000000) (128238861/10000000000) pt192.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1418747533/2000000000) := sin_encl2 _ (1577/2048) (iadd (3414033191/5000000000) (1418747533/2000000000) (imul_nn (1392062289/2000000000) (3480746301/5000000000) pt192.2 hd16.1 (by norm_num)) (imul_px (-132245063/10000000000) (132245063/10000000000) pt192.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (913401199/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1418747533/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1329858511/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1408658299/10000000000) := imul_nn (1329858511/10000000000) (1408658299/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1288083467/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (170938241/1250000000) := imul_nn (1288083467/10000000000) (170938241/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (2788899131/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3905808897/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (155684287/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (381593451/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp196 rp197 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (10058615674732243619/256000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1669295/1048576) (1708881/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3299/2048) (19793/1048576) (by norm_num) hx17
  have hc17r : (-147234401/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-211647401/10000000000) := cos_encl2 _ (3299/2048) (isub (-147234401/2500000000) (-211647401/10000000000) (imul_py (-400328163/10000000000) (-200128421/5000000000) pt195.1 hd17.1 (by norm_num)) (imul_px (-188609441/10000000000) (188609441/10000000000) pt195.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4991323463/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999540281/10000000000) := sin_encl2 _ (3299/2048) (iadd (4991323463/5000000000) (9999540281/10000000000) (imul_nn (9990203551/10000000000) (1248997957/1250000000) pt195.2 hd17.1 (by norm_num)) (imul_nx (-60453/80000000) (60453/80000000) pt195.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-147234401/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-211647401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4991323463/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9999540281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-109519291/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-38496447/10000000000) := imul_px (-109519291/10000000000) (-38496447/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1815738997/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1859522207/10000000000) := imul_nn (1815738997/10000000000) (1859522207/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (4186531/15625000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (77346249/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2127107571/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3385896011/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1571095683/10000000000) (-213513081/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (29499076773/10000000000) (47000799657/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-1861827947/10000000000) (-654439599/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (26066153143/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (45278794653/10000000000) := iadd (26066153143/10000000000) (45278794653/10000000000) (iadd (2792798109/1000000000) (11483308563/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18579039603/5000000000) (26841754307/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-275104051/2000000000) (-423759711/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (30867562949/10000000000) (31611877519/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (6393721109/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (75598331/31250000) := isub (6393721109/10000000000) (75598331/31250000) (isub (9501399657/2500000000) (55059028869/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (3834607/2500000000) (11123053/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (5036193261/2000000000) (2581267423/1000000000) hT hi17 (by norm_num)
  have hY := iadd (25196304733/10000000000) (12928583221/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-760137677/5000000000) (-266937521/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-755430897/10000000000) (-361729253/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-49801053/625000000) (44311171/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2443847657/10000000000) (-73928833/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-964680987597/5000000000) (-19256254673/100000000) hm hsq (by norm_num)
  have hwi := imul_nn (26002807617/10000000000) (28196487427/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (3706486937/5000000000) (21130235561/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2360715591/5000000000) (5243199453/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (189600079/156250000) (13186717507/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-77201483/2500000000) (-10010157/1000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-179384571911/5000000000) (-349643325459/10000000000) hw hi17 (by norm_num)
  have hZI := isub (349334519527/10000000000) (89667260563/2500000000) g3 g4 (by norm_num)
  have hPR2 : (13197052299/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (4101240479/1250000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (62463807/78125000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (6587013981/2500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13197052299/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (62463807/78125000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (19/32) (77/128) (28429/2048) (97497/524288) (13197052299/10000000000) (62463807/78125000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt150.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt150.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt150.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt150.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3237331817/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6427970081/10000000000) := imul_px (-3237331817/5000000000) (-6427970081/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-322551327/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-48935963/400000000) := imul_px (-322551327/2500000000) (-48935963/400000000) hp2 hs2 (by norm_num)
  have hS2 : (1762668183/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3572029919/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-322551327/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-48935963/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt153.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt153.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt153.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt153.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2316574197/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2279740829/5000000000) := imul_px (-2316574197/5000000000) (-2279740829/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2261179503/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1174502117/5000000000) := imul_nn (2261179503/10000000000) (1174502117/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-276953007/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-987451739/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (194194839/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1125605159/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt156.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt156.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt156.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt156.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3967213497/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (252560463/625000000) := imul_nn (3967213497/10000000000) (252560463/625000000) hp4 hc4 (by norm_num)
  have hi4 : (315100419/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1667742057/10000000000) := imul_nn (315100419/2000000000) (1667742057/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2859401469/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3053515669/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (254647629/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (174584201/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt159.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt159.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt159.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt159.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3594622327/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3522891537/10000000000) := imul_px (-3594622327/10000000000) (-3522891537/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-325598097/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-151332907/1250000000) := imul_px (-325598097/2500000000) (-151332907/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-367610429/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-117343967/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (622041951/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (39567099/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt162.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt162.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt162.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt162.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3221196087/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3288608763/10000000000) := imul_nn (3221196087/10000000000) (3288608763/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-477362347/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-172910027/2000000000) := imul_px (-477362347/5000000000) (-172910027/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2485975229/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (563846579/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (36169901/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (28725353/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt165.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt165.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt165.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt165.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-941369101/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-53227077/625000000) := imul_px (-941369101/10000000000) (-53227077/625000000) hp7 hc7 (by norm_num)
  have hi7 : (727745971/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2979140847/10000000000) := imul_nn (727745971/2500000000) (2979140847/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (96537883/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1967599663/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (800085773/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (231079667/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt168.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt168.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt168.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt168.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1209901533/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-46753643/200000000) := imul_px (-1209901533/5000000000) (-46753643/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-798241821/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-376199087/2500000000) := imul_px (-798241821/5000000000) (-376199087/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-437598469/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-370082487/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (32077189/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (548119581/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt171.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt171.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt171.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt171.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (767865677/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (812620847/5000000000) := imul_nn (767865677/5000000000) (812620847/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2161270717/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-415654907/2000000000) := imul_px (-2161270717/10000000000) (-415654907/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (41283401/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1255159207/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-557411267/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (114203789/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt174.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt174.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt174.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt174.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1049736949/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2176738511/10000000000) := imul_nn (1049736949/5000000000) (2176738511/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1213788103/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (325524571/2500000000) := imul_nn (1213788103/10000000000) (325524571/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1380004157/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1715948859/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (164094209/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1416302073/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt177.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt177.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt177.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt177.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-348936541/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-613498923/10000000000) := imul_px (-348936541/5000000000) (-613498923/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (443226533/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (455905383/2000000000) := imul_nn (443226533/2000000000) (455905383/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (32220863/156250000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (563679759/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2872509501/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (923957247/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt180.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt180.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt180.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt180.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-279829291/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-273690207/1250000000) := imul_px (-279829291/1250000000) (-273690207/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (139938569/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (216080919/10000000000) := imul_nn (139938569/10000000000) (216080919/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-22062387/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (628877139/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (301244807/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3911909907/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt183.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt183.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt183.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt183.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1130432531/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2043343/19531250) := imul_px (-1130432531/10000000000) (-2043343/19531250) hp13 hc13 (by norm_num)
  have hi13 : (-18521257/100000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1778154617/10000000000) := imul_px (-18521257/100000000) (-1778154617/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1306931627/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-417314477/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (116032237/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (213375529/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (468465664223161979/12800000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2717195/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5325/1024) (9205/524288) (by norm_num) hx14
  have hc14r : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841985461/10000000000) := cos_encl2 _ (5325/1024) (isub (2265538203/5000000000) (4841985461/10000000000) (imul_nn (937233949/2000000000) (2343446061/5000000000) pt186.1 hd14.1 (by norm_num)) (imul_nx (-155093339/10000000000) (155093339/10000000000) pt186.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749981377/10000000000) := sin_encl2 _ (5325/1024) (iadd (-8915919759/10000000000) (-8749981377/10000000000) (imul_py (-4416815659/5000000000) (-4416134909/5000000000) pt186.2 hd14.1 (by norm_num)) (imul_px (-82288441/10000000000) (82288441/10000000000) pt186.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841985461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749981377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (907359257/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (494909941/5000000000) := imul_nn (907359257/10000000000) (494909941/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1822631381/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-438051353/2500000000) := imul_px (-1822631381/10000000000) (-438051353/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-39957237/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (114501081/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-662309011/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (190774939/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6475665/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12611/2048) (18833/1048576) (by norm_num) hx15
  have hc15r : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242983141/1250000000) := cos_encl2 _ (12611/2048) (isub (1979462539/2000000000) (1242983141/1250000000) (imul_nn (9919788797/10000000000) (4960694513/5000000000) pt189.1 hd15.1 (by norm_num)) (imul_nx (-11238051/5000000000) (11238051/5000000000) pt189.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268254923/2500000000) := sin_encl2 _ (12611/2048) (iadd (-1429608711/10000000000) (-268254923/2500000000) (imul_py (-1251415123/10000000000) (-7820083/62500000) pt189.2 hd15.1 (by norm_num)) (imul_px (-44548397/2500000000) (44548397/2500000000) pt189.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1242983141/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-268254923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1900362219/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1950128239/10000000000) := imul_nn (1900362219/10000000000) (1950128239/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-140182931/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-6438383/312500000) := imul_px (-140182931/5000000000) (-6438383/312500000) hp15 hs15 (by norm_num)
  have hS15 : (1500789849/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (630658411/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-942674873/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (87760811/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp198 rp199 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (19686766222256897621/512000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (197027/262144) (206685/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1577/2048) (4829/262144) (by norm_num) hx16
  have hc16r : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (913401199/1250000000) := cos_encl2 _ (1577/2048) (isub (3524756907/5000000000) (913401199/1250000000) (imul_nn (287110107/400000000) (7178970731/10000000000) pt192.1 hd16.1 (by norm_num)) (imul_px (-128238861/10000000000) (128238861/10000000000) pt192.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1418747533/2000000000) := sin_encl2 _ (1577/2048) (iadd (3414033191/5000000000) (1418747533/2000000000) (imul_nn (1392062289/2000000000) (3480746301/5000000000) pt192.2 hd16.1 (by norm_num)) (imul_px (-132245063/10000000000) (132245063/10000000000) pt192.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (913401199/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1418747533/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (325340517/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1378473819/10000000000) := imul_nn (325340517/2500000000) (1378473819/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1260482187/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1338203253/10000000000) := imul_nn (1260482187/10000000000) (1338203253/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2802151917/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3901107463/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (158903657/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (12109799/80000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3051605/16777216) := rpow_mid 17 (by norm_num) rp200 rp201 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (10058615674732243619/256000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1669295/1048576) (1708881/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3299/2048) (19793/1048576) (by norm_num) hx17
  have hc17r : (-147234401/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-211647401/10000000000) := cos_encl2 _ (3299/2048) (isub (-147234401/2500000000) (-211647401/10000000000) (imul_py (-400328163/10000000000) (-200128421/5000000000) pt195.1 hd17.1 (by norm_num)) (imul_px (-188609441/10000000000) (188609441/10000000000) pt195.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4991323463/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999540281/10000000000) := sin_encl2 _ (3299/2048) (iadd (4991323463/5000000000) (9999540281/10000000000) (imul_nn (9990203551/10000000000) (1248997957/1250000000) pt195.2 hd17.1 (by norm_num)) (imul_nx (-60453/80000000) (60453/80000000) pt195.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-147234401/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-211647401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4991323463/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9999540281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-53560881/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-37653703/10000000000) := imul_px (-53560881/5000000000) (-37653703/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1775989807/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (909407351/5000000000) := imul_nn (1775989807/10000000000) (909407351/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (539006031/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (12073293/31250000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2093797121/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3332539577/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-769672429/5000000000) (-526373077/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (29037121987/10000000000) (46260140447/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-910534977/5000000000) (-640112951/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1027068287/400000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (22283640671/5000000000) := iadd (1027068287/400000000) (22283640671/5000000000) (iadd (27497777129/10000000000) (45207394293/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18687560171/5000000000) (53629944797/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-663904369/5000000000) (-1635779/20000000) hM hI17 (by norm_num)
  have f3 := icmul (30191826719/10000000000) (15459924967/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1818289977/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (773935213/312500000) := isub (1818289977/2500000000) (773935213/312500000) (isub (19096504921/5000000000) (10991550707/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (14708477/10000000000) (2667583/625000000) hM hr17 (by norm_num)
  have u2 := imul_nn (24052459/9765625) (25247599201/10000000000) hT hi17 (by norm_num)
  have hY := iadd (24644426493/10000000000) (25290280529/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-74349721/500000000) (-52218773/1000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-724683983/10000000000) (-346873009/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-396624201/5000000000) (202496253/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1929346106053/10000000000) (-1925609598159/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (28169708251/10000000000) (30365447999/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (725063319/1000000000) (20667495439/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (5002911471/10000000000) (2761456163/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (12253544661/10000000000) (5238081553/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-32528003/1000000000) (-53034691/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-175456153147/5000000000) (-341986301859/10000000000) hw hi17 (by norm_num)
  have hZI := isub (341661021829/10000000000) (21925389807/625000000) g3 g4 (by norm_num)
  have hPR2 : (2618326661/2000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (1011670389/312500000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8846720711/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (13441094717/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2618326661/2000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8846720711/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (77/128) (39/64) (28429/2048) (3051605/16777216) (2618326661/2000000000) (8846720711/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp151 rp152 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (9852740598056104503/1024000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (437601/131072) (438815/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6847/2048) (607/131072) (by norm_num) hx2
  have hc2r : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957590989/2000000000) := cos_encl2 _ (6847/2048) (isub (-2451653103/2500000000) (-1957590989/2000000000) (imul_py (-9797336209/10000000000) (-2449307787/2500000000) pt202.1 hd2.1 (by norm_num)) (imul_nx (-9276203/10000000000) (9276203/10000000000) pt202.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957655121/10000000000) := sin_encl2 _ (6847/2048) (iadd (-512105091/2500000000) (-1957655121/10000000000) (imul_py (-2003048483/10000000000) (-1001513501/5000000000) pt202.2 hd2.1 (by norm_num)) (imul_nx (-45371881/10000000000) (45371881/10000000000) pt202.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957590989/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957655121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3249021199/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6450650657/10000000000) := imul_px (-3249021199/5000000000) (-6450650657/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-169665143/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1290172397/10000000000) := imul_px (-169665143/1250000000) (-1290172397/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1750978801/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3549349343/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-169665143/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1290172397/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp154 rp155 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (15616224377259601681/1024000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406927/524288) (1414705/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5511/2048) (3889/524288) (by norm_num) hx3
  have hc3r : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4484488641/5000000000) := cos_encl2 _ (5511/2048) (isub (-9033843731/10000000000) (-4484488641/5000000000) (imul_py (-1125191791/1250000000) (-1800257337/2000000000) pt203.1 hd3.1 (by norm_num)) (imul_px (-32309403/10000000000) (32309403/10000000000) pt203.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2211250011/5000000000) := sin_encl2 _ (5511/2048) (iadd (536104901/1250000000) (2211250011/5000000000) (imul_nn (4355609699/10000000000) (4355729531/10000000000) pt203.2 hd3.1 (by norm_num)) (imul_nx (-66770491/10000000000) (66770491/10000000000) pt203.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4484488641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2211250011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2352620997/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2315765251/5000000000) := imul_px (-2352620997/5000000000) (-2315765251/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2214732961/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2303441751/10000000000) := imul_nn (2214732961/10000000000) (2303441751/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-150410549/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1082181159/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (857411817/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (506634677/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp157 rp158 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (19705481196125428491/1024000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (206609/524288) (216303/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (413/1024) (4847/524288) (by norm_num) hx4
  have hc4r : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9233913227/10000000000) := cos_encl2 _ (413/1024) (isub (2290238073/2500000000) (9233913227/10000000000) (imul_nn (1149654529/1250000000) (9197629287/10000000000) pt204.1 hd4.1 (by norm_num)) (imul_px (-1814197/500000000) (1814197/500000000) pt204.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004887671/5000000000) := sin_encl2 _ (413/1024) (iadd (767908989/2000000000) (2004887671/5000000000) (imul_nn (1962288141/5000000000) (784948801/2000000000) pt204.2 hd4.1 (by norm_num)) (imul_px (-85031337/10000000000) (85031337/10000000000) pt204.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9233913227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2004887671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3978906863/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4054271411/10000000000) := imul_nn (3978906863/10000000000) (4054271411/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (20845529/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1760544759/10000000000) := imul_nn (20845529/125000000) (1760544759/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2775622471/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (743022563/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2525054137/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2773814113/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp160 rp161 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (45754710412562504643/2048000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3683935/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7173/2048) (11359/1048576) (by norm_num) hx5
  have hc5r : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658589409/5000000000) := cos_encl2 _ (7173/2048) (isub (-4697111041/5000000000) (-4658589409/5000000000) (imul_py (-935597493/1000000000) (-935542597/1000000000) pt205.1 hd5.1 (by norm_num)) (imul_nx (-2390447/625000000) (2390447/625000000) pt205.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342912607/1000000000) := sin_encl2 _ (7173/2048) (iadd (-3632035793/10000000000) (-342912607/1000000000) (imul_py (-3530684513/10000000000) (-70609547/200000000) pt205.2 hd5.1 (by norm_num)) (imul_nx (-1266891/125000000) (1266891/125000000) pt205.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4658589409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-342912607/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-5645047/15625000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3538425917/10000000000) := imul_px (-5645047/15625000) (-3538425917/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-21825131/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1302294267/10000000000) := imul_px (-21825131/156250000) (-1302294267/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-837207609/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-113267133/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1128245753/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (735759923/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp163 rp164 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (50937929950657822909/2048000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3157395/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6179/1024) (6253/524288) (by norm_num) hx6
  have hc6r : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860485823/5000000000) := cos_encl2 _ (6179/1024) (isub (9661498189/10000000000) (4860485823/5000000000) (imul_nn (302840321/312500000) (9691579563/10000000000) pt206.1 hd6.1 (by norm_num)) (imul_nx (-29392083/10000000000) (29392083/10000000000) pt206.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348640333/10000000000) := sin_encl2 _ (6179/1024) (iadd (-515998357/2000000000) (-2348640333/10000000000) (imul_py (-2464403697/10000000000) (-2464228421/10000000000) pt206.2 hd6.1 (by norm_num)) (imul_px (-14448511/1250000000) (14448511/1250000000) pt206.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860485823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2348640333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (411005521/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3354923297/10000000000) := imul_nn (411005521/1250000000) (3354923297/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-111301561/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-199824939/2500000000) := imul_px (-111301561/1250000000) (-199824939/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2450836559/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (174286727/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (47566653/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (67222009/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (55320279627466940591/2048000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (998805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3875/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37931529/125000000) := cos_encl2 _ (3875/2048) (isub (-3281094659/10000000000) (-37931529/125000000) (imul_py (-3157941493/10000000000) (-1578837743/5000000000) pt207.1 hd7.1 (by norm_num)) (imul_px (-61576583/5000000000) (61576583/5000000000) pt207.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905853159/2000000000) := sin_encl2 _ (3875/2048) (iadd (2361622377/2500000000) (1905853159/2000000000) (imul_nn (4743739017/5000000000) (9488277269/10000000000) pt207.2 hd7.1 (by norm_num)) (imul_nx (-20494263/5000000000) (20494263/5000000000) pt207.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-37931529/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905853159/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1033337117/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-235315657/2500000000) := imul_px (-1033337117/10000000000) (-235315657/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2930157239/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3001115499/10000000000) := imul_nn (2930157239/10000000000) (3001115499/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (708749721/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (461831251/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (395998813/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3673335589/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp169 rp170 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (59116443588389476529/2048000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1971563/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7673/2048) (7275/524288) (by norm_num) hx8
  have hc8r : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4072684779/5000000000) := cos_encl2 _ (7673/2048) (isub (-4152000693/5000000000) (-4072684779/5000000000) (imul_py (-514067587/625000000) (-514018097/625000000) pt208.1 hd8.1 (by norm_num)) (imul_nx (-39459997/5000000000) (39459997/5000000000) pt208.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114570987/2000000000) := sin_encl2 _ (7673/2048) (iadd (-2900832153/5000000000) (-1114570987/2000000000) (imul_py (-2843766697/5000000000) (-5686985847/10000000000) pt208.2 hd8.1 (by norm_num)) (imul_nx (-3566591/312500000) (3566591/312500000) pt208.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4072684779/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1114570987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-483178857/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1165777111/5000000000) := imul_px (-483178857/2000000000) (-1165777111/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-337577199/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-159519017/1000000000) := imul_px (-337577199/2000000000) (-159519017/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-998394843/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-242114609/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1480104509/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2078145419/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp172 rp173 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (15616224377266197209/512000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5659117/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11023/2048) (15341/1048576) (by norm_num) hx9
  have hc9r : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3162016863/5000000000) := cos_encl2 _ (11023/2048) (isub (1523501553/2500000000) (3162016863/5000000000) (imul_nn (388042981/625000000) (3104676121/5000000000) pt209.1 hd9.1 (by norm_num)) (imul_nx (-28670371/2500000000) (28670371/2500000000) pt209.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7746935093/10000000000) := sin_encl2 _ (11023/2048) (iadd (-19823659/25000000) (-7746935093/10000000000) (imul_py (-1959654701/2500000000) (-7837779889/10000000000) pt209.2 hd9.1 (by norm_num)) (imul_px (-22711199/2500000000) (22711199/2500000000) pt209.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3162016863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7746935093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (325009577/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (85779379/500000000) := imul_nn (325009577/2000000000) (85779379/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1075554769/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-129113961/625000000) := imul_px (-1075554769/5000000000) (-129113961/625000000) hp9 hs9 (by norm_num)
  have hS9 : (313326521/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (615679181/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-671005029/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (12322043/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp175 rp176 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (6546019160870112419/204800000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (286577/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1151/2048) (8079/524288) (by norm_num) hx10
  have hc10r : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (133499429/156250000) := cos_encl2 _ (1151/2048) (isub (261835247/312500000) (133499429/156250000) (imul_nn (8460843359/10000000000) (8461848001/10000000000) pt210.1 hd10.1 (by norm_num)) (imul_px (-16423091/2000000000) (16423091/2000000000) pt210.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (27296441/50000000) := sin_encl2 _ (1151/2048) (iadd (5197870341/10000000000) (27296441/50000000) (imul_nn (5328262931/10000000000) (532889561/1000000000) pt210.2 hd10.1 (by norm_num)) (imul_px (-13039259/1000000000) (13039259/1000000000) pt210.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (133499429/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (27296441/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1048540823/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (8504909/39062500) := imul_nn (1048540823/5000000000) (8504909/39062500) hp10 hc10 (by norm_num)
  have hi10 : (40654883/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (347797363/2500000000) := imul_nn (40654883/312500000) (347797363/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (85116709/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1704307533/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (629951227/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (280702299/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp178 rp179 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (34084882355179125593/1024000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960599/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1931/1024) (16745/1048576) (by norm_num) hx11
  have hc11r : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1472708497/5000000000) := cos_encl2 _ (1931/1024) (isub (-649897587/2000000000) (-1472708497/5000000000) (imul_py (-1548824977/5000000000) (-123890199/400000000) pt211.1 hd11.1 (by norm_num)) (imul_px (-151837981/10000000000) (151837981/10000000000) pt211.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9557598737/10000000000) := sin_encl2 _ (1931/1024) (iadd (4728725953/5000000000) (9557598737/10000000000) (imul_nn (1901383827/2000000000) (2377032877/2500000000) pt211.2 hd11.1 (by norm_num)) (imul_nx (-49467229/10000000000) (49467229/10000000000) pt211.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1472708497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9557598737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-782507179/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-34805973/500000000) := imul_px (-782507179/10000000000) (-34805973/500000000) hp11 hc11 (by norm_num)
  have hi11 : (1117586463/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (575389859/2500000000) := imul_nn (1117586463/5000000000) (575389859/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1941227509/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1356247803/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2865124153/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3705070931/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp181 rp182 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (70643411146796414027/2048000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227289/1048576) (3261799/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6337/2048) (17255/1048576) (by norm_num) hx12
  have hc12r : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9979647929/10000000000) := cos_encl2 _ (6337/2048) (isub (-9996579471/10000000000) (-9979647929/10000000000) (imul_py (-9988789913/10000000000) (-9987437487/10000000000) pt212.1 hd12.1 (by norm_num)) (imul_px (-3894779/5000000000) (3894779/5000000000) pt212.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (637738797/10000000000) := sin_encl2 _ (6337/2048) (iadd (154465317/5000000000) (637738797/10000000000) (imul_nn (473302669/10000000000) (236683381/5000000000) pt212.2 hd12.1 (by norm_num)) (imul_nx (-32874407/2000000000) (32874407/2000000000) pt212.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9979647929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (637738797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-571515359/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2238308599/10000000000) := imul_px (-571515359/2500000000) (-2238308599/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (69289227/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (145840893/10000000000) := imul_nn (69289227/10000000000) (145840893/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-344833927/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (474187007/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (146720669/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (240681989/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp184 rp185 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (72918945283247368971/2048000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4392509/1048576) (4428227/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4307/1024) (17859/1048576) (by norm_num) hx13
  have hc13r : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2350048667/5000000000) := cos_encl2 _ (4307/1024) (isub (-4998694231/10000000000) (-2350048667/5000000000) (imul_py (-1212436871/2500000000) (-4849044081/10000000000) pt213.1 hd13.1 (by norm_num)) (imul_nx (-148946747/10000000000) (148946747/10000000000) pt213.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2165353461/2500000000) := sin_encl2 _ (4307/1024) (iadd (-1765576169/2000000000) (-2165353461/2500000000) (imul_py (-2186320387/2500000000) (-8744013141/10000000000) pt213.2 hd13.1 (by norm_num)) (imul_nx (-82599297/10000000000) (82599297/10000000000) pt213.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2350048667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2165353461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-545033297/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1004615851/10000000000) := imul_px (-545033297/5000000000) (-1004615851/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-481274587/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-185132201/1000000000) := imul_px (-481274587/2500000000) (-185132201/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1434900521/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-132607211/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (126164379/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (999794907/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp187 rp188 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (937822010295068791/25600000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5508129/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5361/1024) (18465/1048576) (by norm_num) hx14
  have hc14r : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2573524477/5000000000) := cos_encl2 _ (5361/1024) (isub (2420577719/5000000000) (2573524477/5000000000) (imul_nn (998743/2000000) (312155587/625000000) pt214.1 hd14.1 (by norm_num)) (imul_nx (-76279781/5000000000) (76279781/5000000000) pt214.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8574139053/10000000000) := sin_encl2 _ (5361/1024) (iadd (-1750276839/2000000000) (-8574139053/10000000000) (imul_py (-8663433253/10000000000) (-1732417999/2000000000) pt214.2 hd14.1 (by norm_num)) (imul_px (-43975471/5000000000) (43975471/5000000000) pt214.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2573524477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8574139053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (494824381/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1074100769/10000000000) := imul_nn (494824381/5000000000) (1074100769/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-365252733/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-350552103/2000000000) := imul_px (-365252733/2000000000) (-350552103/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-445251759/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (21746877/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-816948633/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (246829299/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp190 rp191 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (76987159167108033259/2048000000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6512981/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3171/512) (18773/1048576) (by norm_num) hx15
  have hc15r : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975743843/10000000000) := cos_encl2 _ (3171/512) (isub (9942027229/10000000000) (9975743843/10000000000) (imul_nn (9958087443/10000000000) (9959683629/10000000000) pt215.1 hd15.1 (by norm_num)) (imul_nx (-8030107/5000000000) (8030107/5000000000) pt215.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-179649149/2500000000) := sin_encl2 _ (3171/512) (iadd (-1075363329/10000000000) (-179649149/2500000000) (imul_py (-448525923/5000000000) (-896908079/10000000000) pt215.2 hd15.1 (by norm_num)) (imul_px (-178311483/10000000000) (178311483/10000000000) pt215.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9975743843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-179649149/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (974882419/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (999105719/5000000000) := imul_nn (974882419/5000000000) (999105719/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-43080563/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-140926427/10000000000) := imul_px (-43080563/2000000000) (-140926427/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1504513079/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2541883363/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-129043931/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (13237859/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp193 rp194 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (39410962392264019609/1024000000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (865211/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (413/512) (19387/1048576) (by norm_num) hx16
  have hc16r : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3526380253/5000000000) := cos_encl2 _ (413/512) (isub (3392305327/5000000000) (3526380253/5000000000) (imul_nn (345904713/500000000) (69192769/100000000) pt216.1 hd16.1 (by norm_num)) (imul_px (-66741803/5000000000) (66741803/5000000000) pt216.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1836899447/2500000000) := sin_encl2 _ (413/512) (iadd (7090504389/10000000000) (1836899447/2500000000) (imul_nn (7218434097/10000000000) (90245851/125000000) pt216.2 hd16.1 (by norm_num)) (imul_px (-31982427/2500000000) (31982427/2500000000) pt216.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3526380253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1836899447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1279885743/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (679803247/5000000000) := imul_nn (1279885743/10000000000) (679803247/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (267518239/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (708222097/5000000000) := imul_nn (267518239/2000000000) (708222097/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1392199411/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3901489857/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (305239747/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (761173533/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp196 rp197 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (20136355539536860351/512000000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1748157/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (211/128) (19645/1048576) (by norm_num) hx17
  have hc17r : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58871087/1000000000) := cos_encl2 _ (211/128) (isub (-15037763/156250000) (-58871087/1000000000) (imul_py (-775631913/10000000000) (-775495789/10000000000) pt217.1 hd17.1 (by norm_num)) (imul_px (-186784919/10000000000) (186784919/10000000000) pt217.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (312012681/312500000) := sin_encl2 _ (211/128) (iadd (1990718653/2000000000) (312012681/312500000) (imul_nn (9968124677/10000000000) (498493719/500000000) pt217.2 hd17.1 (by norm_num)) (imul_nx (-3632853/2500000000) (3632853/2500000000) pt217.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-58871087/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (312012681/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-7158871/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-21416069/2000000000) := imul_px (-7158871/400000000) (-21416069/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (45261361/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (928353893/5000000000) := imul_nn (45261361/250000000) (928353893/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2605427047/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (474301189/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2115694187/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (844763713/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1507899/8388608) := rpow_mid 18 (by norm_num) rp219 rp220 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (10271297338150415387/256000000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540845/1048576) (2581203/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2501/1024) (20179/1048576) (by norm_num) hx18
  have hc18r : (-7777367991/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7528234469/10000000000) := cos_encl2 _ (2501/1024) (isub (-7777367991/10000000000) (-7528234469/10000000000) (imul_py (-7653509829/10000000000) (-7652092631/10000000000) pt218.1 hd18.1 (by norm_num)) (imul_px (-61929081/5000000000) (61929081/5000000000) pt218.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1571913497/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583417023/10000000000) := sin_encl2 _ (2501/1024) (iadd (1571913497/2500000000) (6583417023/10000000000) (imul_nn (6434939617/10000000000) (3218065697/5000000000) pt218.2 hd18.1 (by norm_num)) (imul_nx (-147285629/10000000000) (147285629/10000000000) pt218.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7777367991/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7528234469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1571913497/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583417023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-279605041/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-330756129/2500000000) := imul_px (-279605041/2000000000) (-330756129/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (276250707/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (118340587/1000000000) := imul_nn (276250707/2500000000) (118340587/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (603700921/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (617846249/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (644139403/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2281230361/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2920521/16777216) := rpow_mid 19 (by norm_num) rp222 rp223 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (83707455738695971071/2048000000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1663695/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6539/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-399876573/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-155857399/156250000) := cos_encl2 _ (6539/2048) (isub (-399876573/400000000) (-155857399/156250000) (imul_py (-9986855489/10000000000) (-2496233093/2500000000) pt221.1 hd19.1 (by norm_num)) (imul_nx (-2514709/2500000000) (2514709/2500000000) pt221.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-14170977/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15823593/500000000) := sin_encl2 _ (6539/2048) (iadd (-14170977/200000000) (-15823593/500000000) (imul_py (-256279853/5000000000) (-128115251/2500000000) pt221.2 hd19.1 (by norm_num)) (imul_nx (-24498643/1250000000) (24498643/1250000000) pt221.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-399876573/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-155857399/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-14170977/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-15823593/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-54382157/312500000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-848451153/5000000000) := imul_px (-54382157/312500000) (-848451153/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-123341787/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-53837457/10000000000) := imul_px (-123341787/10000000000) (-53837457/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-266413591/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (77448269/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (774338807/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (901724653/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2767379/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (708229/4194304) := rpow_mid 20 (by norm_num) rp225 rp226 h1 h2
  have hx20r : (85165672804839630021/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (10655819697034733059/256000000000000000) := imul_nn (85165672804839630021/2048000000000000000) (10655819697034733059/256000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2037045/524288) (2057931/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (3999/1024) (10443/524288) (by norm_num) hx20
  have hc20r : (-7360706259/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083767617/10000000000) := cos_encl2 _ (3999/1024) (isub (-7360706259/10000000000) (-7083767617/10000000000) (imul_py (-1444590671/2000000000) (-7221520521/10000000000) pt224.1 hd20.1 (by norm_num)) (imul_nx (-17219113/1250000000) (17219113/1250000000) pt224.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7059717347/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3385302741/5000000000) := sin_encl2 _ (3999/1024) (iadd (-7059717347/10000000000) (-3385302741/5000000000) (imul_py (-6915847371/10000000000) (-3457237729/5000000000) pt224.2 hd20.1 (by norm_num)) (imul_nx (-17983747/1250000000) (17983747/1250000000) pt224.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-7360706259/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7083767617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7059717347/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3385302741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-621445851/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-23369157/200000000) := imul_px (-621445851/5000000000) (-23369157/200000000) hp20 hc20 (by norm_num)
  have hi20 : (-1192068233/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1116802181/10000000000) := imul_px (-1192068233/10000000000) (-1116802181/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-443929721/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9849379/250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (381057399/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (847955271/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (335917/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1376013/8388608) := rpow_mid 21 (by norm_num) rp228 rp229 h1 h2
  have hx21r : (86552728382012412349/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (67683539443658789/1600000000000000) := imul_nn (86552728382012412349/2048000000000000000) (67683539443658789/1600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4784555/1048576) (4826709/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4693/1024) (21077/1048576) (by norm_num) hx21
  have hc21r : (-1489530989/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-272654629/2500000000) := cos_encl2 _ (4693/1024) (isub (-1489530989/10000000000) (-272654629/2500000000) (imul_py (-51608203/400000000) (-128994443/1000000000) pt227.1 hd21.1 (by norm_num)) (imul_nx (-99662957/5000000000) (99662957/5000000000) pt227.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1988470629/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888482083/10000000000) := sin_encl2 _ (4693/1024) (iadd (-1988470629/2000000000) (-9888482083/10000000000) (imul_py (-9916419257/10000000000) (-9914415971/10000000000) pt227.2 hd21.1 (by norm_num)) (imul_nx (-405217/156250000) (405217/156250000) pt227.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1489530989/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-272654629/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1988470629/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9888482083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-24433303/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-174692773/10000000000) := imul_px (-24433303/1000000000) (-174692773/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-326175861/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-197989299/1250000000) := imul_px (-326175861/2000000000) (-197989299/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-1010025957/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-568667933/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27440769/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (451976673/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (226578629/10000000000) (820646091/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (29758973/78125000) (2512001603/1000000000) hT hI21 (by norm_num)
  have e3 := icmul (-513099363/1000000000) (-3668548233/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-1095266457/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (696003559/312500000) := iadd (-1095266457/10000000000) (696003559/312500000) (iadd (4035727173/10000000000) (25940662121/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14033837223/5000000000) (-3946938639/5000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-367231047/5000000000) (-109334313/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-6849693081/2000000000) (-4157775279/1250000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (5303862099/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (27089050221/10000000000) := isub (5303862099/10000000000) (27089050221/10000000000) (isub (-27958340133/10000000000) (-447463449/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (69604151/10000000000) (49630147/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-22660303469/10000000000) (-21986866333/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-11295349659/5000000000) (-21887606039/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3394892921/10000000000) (-484994223/2000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (63109089/1000000000) (331272359/5000000000) hM hi21 (by norm_num)
  have hYI := isub (-4057437639/10000000000) (-611212401/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2443847657/10000000000) (-73928833/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-193302383423/1000000000) (-120580240637/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (5205505371/2000000000) (14111633301/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (33703194569/10000000000) (5903769631/1250000000) hw hr21 (by norm_num)
  have g2 := imul_px (-4602874143/10000000000) (-4122537437/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (14550160213/5000000000) (43107619611/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5516701/80000000) (-113670521/2500000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (305582045657/10000000000) (78813214183/2500000000) hw hi21 (by norm_num)
  have hZI := isub (-315942444357/10000000000) (-306036727741/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1245501753/1250000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (3373852553/1000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2789076621/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (13951668791/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1245501753/1250000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2789076621/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (19/32) (77/128) (3557/256) (1376013/8388608) (1245501753/1250000000) (2789076621/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (9852740598056104503/1024000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (437601/131072) (438815/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6847/2048) (607/131072) (by norm_num) hx2
  have hc2r : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957590989/2000000000) := cos_encl2 _ (6847/2048) (isub (-2451653103/2500000000) (-1957590989/2000000000) (imul_py (-9797336209/10000000000) (-2449307787/2500000000) pt202.1 hd2.1 (by norm_num)) (imul_nx (-9276203/10000000000) (9276203/10000000000) pt202.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957655121/10000000000) := sin_encl2 _ (6847/2048) (iadd (-512105091/2500000000) (-1957655121/10000000000) (imul_py (-2003048483/10000000000) (-1001513501/5000000000) pt202.2 hd2.1 (by norm_num)) (imul_nx (-45371881/10000000000) (45371881/10000000000) pt202.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957590989/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957655121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-807868699/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6415813057/10000000000) := imul_px (-807868699/1250000000) (-6415813057/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-168748863/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-160400581/1250000000) := imul_px (-168748863/1250000000) (-160400581/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (442131301/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3584186943/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-168748863/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-160400581/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (15616224377259601681/1024000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406927/524288) (1414705/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5511/2048) (3889/524288) (by norm_num) hx3
  have hc3r : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4484488641/5000000000) := cos_encl2 _ (5511/2048) (isub (-9033843731/10000000000) (-4484488641/5000000000) (imul_py (-1125191791/1250000000) (-1800257337/2000000000) pt203.1 hd3.1 (by norm_num)) (imul_px (-32309403/10000000000) (32309403/10000000000) pt203.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2211250011/5000000000) := sin_encl2 _ (5511/2048) (iadd (536104901/1250000000) (2211250011/5000000000) (imul_nn (4355609699/10000000000) (4355729531/10000000000) pt203.2 hd3.1 (by norm_num)) (imul_nx (-66770491/10000000000) (66770491/10000000000) pt203.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4484488641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2211250011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4665029873/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1147987181/2500000000) := imul_px (-4665029873/10000000000) (-1147987181/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2195805509/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (570938997/2500000000) := imul_nn (2195805509/10000000000) (570938997/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-225595893/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1007761781/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (169162921/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (50027567/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (19705481196125428491/1024000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (206609/524288) (216303/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (413/1024) (4847/524288) (by norm_num) hx4
  have hc4r : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9233913227/10000000000) := cos_encl2 _ (413/1024) (isub (2290238073/2500000000) (9233913227/10000000000) (imul_nn (1149654529/1250000000) (9197629287/10000000000) pt204.1 hd4.1 (by norm_num)) (imul_px (-1814197/500000000) (1814197/500000000) pt204.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004887671/5000000000) := sin_encl2 _ (413/1024) (iadd (767908989/2000000000) (2004887671/5000000000) (imul_nn (1962288141/5000000000) (784948801/2000000000) pt204.2 hd4.1 (by norm_num)) (imul_px (-85031337/10000000000) (85031337/10000000000) pt204.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9233913227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2004887671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1968022911/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2005299491/5000000000) := imul_nn (1968022911/5000000000) (2005299491/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1649678369/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (6966321/40000000) := imul_nn (1649678369/10000000000) (6966321/40000000) hp4 hs4 (by norm_num)
  have hS4 : (2808066357/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3002837201/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1247746487/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (274213159/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (45754710412562504643/2048000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3683935/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7173/2048) (11359/1048576) (by norm_num) hx5
  have hc5r : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658589409/5000000000) := cos_encl2 _ (7173/2048) (isub (-4697111041/5000000000) (-4658589409/5000000000) (imul_py (-935597493/1000000000) (-935542597/1000000000) pt205.1 hd5.1 (by norm_num)) (imul_nx (-2390447/625000000) (2390447/625000000) pt205.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342912607/1000000000) := sin_encl2 _ (7173/2048) (iadd (-3632035793/10000000000) (-342912607/1000000000) (imul_py (-3530684513/10000000000) (-70609547/200000000) pt205.2 hd5.1 (by norm_num)) (imul_nx (-1266891/125000000) (1266891/125000000) pt205.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4658589409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-342912607/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-111490243/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1747106533/5000000000) := imul_px (-111490243/312500000) (-1747106533/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1379355267/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1286022019/10000000000) := imul_px (-1379355267/10000000000) (-1286022019/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-759621419/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-98275173/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1116137707/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1456109571/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (50937929950657822909/2048000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3157395/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6179/1024) (6253/524288) (by norm_num) hx6
  have hc6r : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860485823/5000000000) := cos_encl2 _ (6179/1024) (isub (9661498189/10000000000) (4860485823/5000000000) (imul_nn (302840321/312500000) (9691579563/10000000000) pt206.1 hd6.1 (by norm_num)) (imul_nx (-29392083/10000000000) (29392083/10000000000) pt206.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348640333/10000000000) := sin_encl2 _ (6179/1024) (iadd (-515998357/2000000000) (-2348640333/10000000000) (imul_py (-2464403697/10000000000) (-2464228421/10000000000) pt206.2 hd6.1 (by norm_num)) (imul_px (-14448511/1250000000) (14448511/1250000000) pt206.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860485823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2348640333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (405292313/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1654143669/5000000000) := imul_nn (405292313/1250000000) (1654143669/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-219508771/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-9852363/125000000) := imul_px (-219508771/2500000000) (-9852363/125000000) hp6 hs6 (by norm_num)
  have hS6 : (496543417/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2816911473/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (238102623/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (667920531/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (55320279627466940591/2048000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (998805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3875/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37931529/125000000) := cos_encl2 _ (3875/2048) (isub (-3281094659/10000000000) (-37931529/125000000) (imul_py (-3157941493/10000000000) (-1578837743/5000000000) pt207.1 hd7.1 (by norm_num)) (imul_px (-61576583/5000000000) (61576583/5000000000) pt207.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905853159/2000000000) := sin_encl2 _ (3875/2048) (iadd (2361622377/2500000000) (1905853159/2000000000) (imul_nn (4743739017/5000000000) (9488277269/10000000000) pt207.2 hd7.1 (by norm_num)) (imul_nx (-20494263/5000000000) (20494263/5000000000) pt207.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-37931529/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905853159/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1017746593/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-231765373/2500000000) := imul_px (-1017746593/10000000000) (-231765373/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2885949003/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (369479503/1250000000) := imul_nn (2885949003/10000000000) (369479503/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (366242623/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1889849981/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1562025813/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (724751311/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (59116443588389476529/2048000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1971563/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7673/2048) (7275/524288) (by norm_num) hx8
  have hc8r : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4072684779/5000000000) := cos_encl2 _ (7673/2048) (isub (-4152000693/5000000000) (-4072684779/5000000000) (imul_py (-514067587/625000000) (-514018097/625000000) pt208.1 hd8.1 (by norm_num)) (imul_nx (-39459997/5000000000) (39459997/5000000000) pt208.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114570987/2000000000) := sin_encl2 _ (7673/2048) (iadd (-2900832153/5000000000) (-1114570987/2000000000) (imul_py (-2843766697/5000000000) (-5686985847/10000000000) pt208.2 hd8.1 (by norm_num)) (imul_nx (-3566591/312500000) (3566591/312500000) pt208.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4072684779/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1114570987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2376963933/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-229398269/1000000000) := imul_px (-2376963933/10000000000) (-229398269/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1660686959/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-784742341/5000000000) := imul_px (-1660686959/10000000000) (-784742341/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-911993441/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-404132709/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1463364667/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2054271873/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (15616224377266197209/512000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5659117/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11023/2048) (15341/1048576) (by norm_num) hx9
  have hc9r : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3162016863/5000000000) := cos_encl2 _ (11023/2048) (isub (1523501553/2500000000) (3162016863/5000000000) (imul_nn (388042981/625000000) (3104676121/5000000000) pt209.1 hd9.1 (by norm_num)) (imul_nx (-28670371/2500000000) (28670371/2500000000) pt209.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7746935093/10000000000) := sin_encl2 _ (11023/2048) (iadd (-19823659/25000000) (-7746935093/10000000000) (imul_py (-1959654701/2500000000) (-7837779889/10000000000) pt209.2 hd9.1 (by norm_num)) (imul_px (-22711199/2500000000) (22711199/2500000000) pt209.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3162016863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7746935093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (199673843/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (168638967/1000000000) := imul_nn (199673843/1250000000) (168638967/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2114499397/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-406132911/2000000000) := imul_px (-2114499397/10000000000) (-406132911/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (685397303/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1282256961/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-65113473/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (11803659/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (6546019160870112419/204800000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (286577/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1151/2048) (8079/524288) (by norm_num) hx10
  have hc10r : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (133499429/156250000) := cos_encl2 _ (1151/2048) (isub (261835247/312500000) (133499429/156250000) (imul_nn (8460843359/10000000000) (8461848001/10000000000) pt210.1 hd10.1 (by norm_num)) (imul_px (-16423091/2000000000) (16423091/2000000000) pt210.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (27296441/50000000) := sin_encl2 _ (1151/2048) (iadd (5197870341/10000000000) (27296441/50000000) (imul_nn (5328262931/10000000000) (532889561/1000000000) pt210.2 hd10.1 (by norm_num)) (imul_px (-13039259/1000000000) (13039259/1000000000) pt210.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (133499429/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (27296441/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (514923683/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (427688081/2000000000) := imul_nn (514923683/2500000000) (427688081/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (7986017/62500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1366387219/10000000000) := imul_nn (7986017/62500000) (1366387219/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (549018407/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1710348683/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (62662799/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1389994537/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (34084882355179125593/1024000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960599/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1931/1024) (16745/1048576) (by norm_num) hx11
  have hc11r : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1472708497/5000000000) := cos_encl2 _ (1931/1024) (isub (-649897587/2000000000) (-1472708497/5000000000) (imul_py (-1548824977/5000000000) (-123890199/400000000) pt211.1 hd11.1 (by norm_num)) (imul_px (-151837981/10000000000) (151837981/10000000000) pt211.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9557598737/10000000000) := sin_encl2 _ (1931/1024) (iadd (4728725953/5000000000) (9557598737/10000000000) (imul_nn (1901383827/2000000000) (2377032877/2500000000) pt211.2 hd11.1 (by norm_num)) (imul_nx (-49467229/10000000000) (49467229/10000000000) pt211.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1472708497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9557598737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-191996129/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-683199961/10000000000) := imul_px (-191996129/2500000000) (-683199961/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (43873793/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (141177779/625000000) := imul_nn (43873793/200000000) (141177779/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1977107519/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (547499481/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (70507941/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3648839001/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (70643411146796414027/2048000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227289/1048576) (3261799/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6337/2048) (17255/1048576) (by norm_num) hx12
  have hc12r : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9979647929/10000000000) := cos_encl2 _ (6337/2048) (isub (-9996579471/10000000000) (-9979647929/10000000000) (imul_py (-9988789913/10000000000) (-9987437487/10000000000) pt212.1 hd12.1 (by norm_num)) (imul_px (-3894779/5000000000) (3894779/5000000000) pt212.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (637738797/10000000000) := sin_encl2 _ (6337/2048) (iadd (154465317/5000000000) (637738797/10000000000) (imul_nn (473302669/10000000000) (236683381/5000000000) pt212.2 hd12.1 (by norm_num)) (imul_nx (-32874407/2000000000) (32874407/2000000000) pt212.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9979647929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (637738797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2242109109/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-68602337/312500000) := imul_px (-2242109109/10000000000) (-68602337/312500000) hp12 hc12 (by norm_num)
  have hi12 : (67957069/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (143036923/10000000000) := imul_nn (67957069/10000000000) (143036923/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-26500159/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (542222621/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2888274709/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (947968981/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (72918945283247368971/2048000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4392509/1048576) (4428227/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4307/1024) (17859/1048576) (by norm_num) hx13
  have hc13r : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2350048667/5000000000) := cos_encl2 _ (4307/1024) (isub (-4998694231/10000000000) (-2350048667/5000000000) (imul_py (-1212436871/2500000000) (-4849044081/10000000000) pt213.1 hd13.1 (by norm_num)) (imul_nx (-148946747/10000000000) (148946747/10000000000) pt213.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2165353461/2500000000) := sin_encl2 _ (4307/1024) (iadd (-1765576169/2000000000) (-2165353461/2500000000) (imul_py (-2186320387/2500000000) (-8744013141/10000000000) pt213.2 hd13.1 (by norm_num)) (imul_nx (-82599297/10000000000) (82599297/10000000000) pt213.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2350048667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2165353461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-534220263/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-246171257/2500000000) := imul_px (-534220263/5000000000) (-246171257/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1886905903/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1814593173/10000000000) := imul_px (-1886905903/10000000000) (-1814593173/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-333360529/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-442462407/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (500684403/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1977282751/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (937822010295068791/25600000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5508129/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5361/1024) (18465/1048576) (by norm_num) hx14
  have hc14r : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2573524477/5000000000) := cos_encl2 _ (5361/1024) (isub (2420577719/5000000000) (2573524477/5000000000) (imul_nn (998743/2000000) (312155587/625000000) pt214.1 hd14.1 (by norm_num)) (imul_nx (-76279781/5000000000) (76279781/5000000000) pt214.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8574139053/10000000000) := sin_encl2 _ (5361/1024) (iadd (-1750276839/2000000000) (-8574139053/10000000000) (imul_py (-8663433253/10000000000) (-1732417999/2000000000) pt214.2 hd14.1 (by norm_num)) (imul_px (-43975471/5000000000) (43975471/5000000000) pt214.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2573524477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8574139053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (19389067/200000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (526091149/5000000000) := imul_nn (19389067/200000000) (526091149/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-17889963/100000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-214624069/1250000000) := imul_px (-17889963/100000000) (-214624069/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-181994383/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (609719891/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-393813747/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (260290199/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (76987159167108033259/2048000000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6512981/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3171/512) (18773/1048576) (by norm_num) hx15
  have hc15r : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975743843/10000000000) := cos_encl2 _ (3171/512) (isub (9942027229/10000000000) (9975743843/10000000000) (imul_nn (9958087443/10000000000) (9959683629/10000000000) pt215.1 hd15.1 (by norm_num)) (imul_nx (-8030107/5000000000) (8030107/5000000000) pt215.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-179649149/2500000000) := sin_encl2 _ (3171/512) (iadd (-1075363329/10000000000) (-179649149/2500000000) (imul_py (-448525923/5000000000) (-896908079/10000000000) pt215.2 hd15.1 (by norm_num)) (imul_px (-178311483/10000000000) (178311483/10000000000) pt215.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9975743843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-179649149/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (954473881/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (489095023/2500000000) := imul_nn (954473881/5000000000) (489095023/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-13180843/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-68988111/5000000000) := imul_px (-13180843/625000000) (-68988111/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (386239749/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2566099983/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-499260491/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (122313977/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp198 rp199 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (39410962392264019609/1024000000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (865211/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (413/512) (19387/1048576) (by norm_num) hx16
  have hc16r : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3526380253/5000000000) := cos_encl2 _ (413/512) (isub (3392305327/5000000000) (3526380253/5000000000) (imul_nn (345904713/500000000) (69192769/100000000) pt216.1 hd16.1 (by norm_num)) (imul_px (-66741803/5000000000) (66741803/5000000000) pt216.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1836899447/2500000000) := sin_encl2 _ (413/512) (iadd (7090504389/10000000000) (1836899447/2500000000) (imul_nn (7218434097/10000000000) (90245851/125000000) pt216.2 hd16.1 (by norm_num)) (imul_px (-31982427/2500000000) (31982427/2500000000) pt216.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3526380253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1836899447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (10019681/80000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (10394321/78125000) := imul_nn (10019681/80000000) (10394321/78125000) hp16 hc16 (by norm_num)
  have hi16 : (261785811/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1386092879/10000000000) := imul_nn (261785811/2000000000) (1386092879/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2797419121/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3896573071/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (310408073/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (188550857/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3051605/16777216) := rpow_mid 17 (by norm_num) rp200 rp201 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (20136355539536860351/512000000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1748157/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (211/128) (19645/1048576) (by norm_num) hx17
  have hc17r : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58871087/1000000000) := cos_encl2 _ (211/128) (isub (-15037763/156250000) (-58871087/1000000000) (imul_py (-775631913/10000000000) (-775495789/10000000000) pt217.1 hd17.1 (by norm_num)) (imul_px (-186784919/10000000000) (186784919/10000000000) pt217.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (312012681/312500000) := sin_encl2 _ (211/128) (iadd (1990718653/2000000000) (312012681/312500000) (imul_nn (9968124677/10000000000) (498493719/500000000) pt217.2 hd17.1 (by norm_num)) (imul_nx (-3632853/2500000000) (3632853/2500000000) pt217.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-58871087/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (312012681/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-43763459/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-104736199/10000000000) := imul_px (-43763459/2500000000) (-104736199/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1770820937/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1816061893/10000000000) := imul_nn (1770820937/10000000000) (1816061893/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (524473057/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (473979609/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (208122901/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3324468749/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2948461/16777216) := rpow_mid 18 (by norm_num) rp230 rp231 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (10271297338150415387/256000000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540845/1048576) (2581203/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2501/1024) (20179/1048576) (by norm_num) hx18
  have hc18r : (-7777367991/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7528234469/10000000000) := cos_encl2 _ (2501/1024) (isub (-7777367991/10000000000) (-7528234469/10000000000) (imul_py (-7653509829/10000000000) (-7652092631/10000000000) pt218.1 hd18.1 (by norm_num)) (imul_px (-61929081/5000000000) (61929081/5000000000) pt218.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1571913497/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583417023/10000000000) := sin_encl2 _ (2501/1024) (iadd (1571913497/2500000000) (6583417023/10000000000) (imul_nn (6434939617/10000000000) (3218065697/5000000000) pt218.2 hd18.1 (by norm_num)) (imul_nx (-147285629/10000000000) (147285629/10000000000) pt218.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7777367991/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7528234469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1571913497/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583417023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1366809977/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1293484081/10000000000) := imul_px (-1366809977/10000000000) (-1293484081/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1080330371/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1156982681/10000000000) := imul_nn (1080330371/10000000000) (1156982681/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (313888827/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2498352791/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3161559381/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (448145143/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1427053/8388608) := rpow_mid 19 (by norm_num) rp232 rp233 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (83707455738695971071/2048000000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1663695/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6539/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-399876573/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-155857399/156250000) := cos_encl2 _ (6539/2048) (isub (-399876573/400000000) (-155857399/156250000) (imul_py (-9986855489/10000000000) (-2496233093/2500000000) pt221.1 hd19.1 (by norm_num)) (imul_nx (-2514709/2500000000) (2514709/2500000000) pt221.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-14170977/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15823593/500000000) := sin_encl2 _ (6539/2048) (iadd (-14170977/200000000) (-15823593/500000000) (imul_py (-256279853/5000000000) (-128115251/2500000000) pt221.2 hd19.1 (by norm_num)) (imul_nx (-24498643/1250000000) (24498643/1250000000) pt221.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-399876573/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-155857399/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-14170977/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-15823593/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-340130963/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1658313117/10000000000) := imul_px (-340130963/2000000000) (-1658313117/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-1883389/156250000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-52613141/10000000000) := imul_px (-1883389/156250000) (-52613141/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-445099507/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (420019837/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (608204497/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4428838289/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-83675827/2500000000) (35468867/2000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (5276686293/1250000000) (7692079001/1250000000) hT hI19 (by norm_num)
  have e3 := icmul (-6462488297/2000000000) (-31507949223/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (9566345551/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (377575339/125000000) := iadd (9566345551/10000000000) (377575339/125000000) (iadd (10469696759/2500000000) (61713976343/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-618444901/1000000000) (5835978751/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-220576907/1250000000) (-74243713/625000000) hM hI19 (by norm_num)
  have f3 := icmul (-35784391/156250000) (-999649679/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-3996899923/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (7863386891/5000000000) := isub (-3996899923/10000000000) (7863386891/5000000000) (isub (-2498274801/5000000000) (6718286379/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (647778561/10000000000) (677604653/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1674803669/10000000000) (-730341301/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-256756277/2500000000) (-6592081/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23629801473/10000000000) (-23019620899/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (2569001/1250000000) (2401321/500000000) hM hi19 (by norm_num)
  have hYI := isub (-23677827893/10000000000) (-23040172907/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1933007965089/10000000000) (-1929267981051/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (14098243713/5000000000) (3039428711/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (159966519959/5000000000) (328737930327/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-366363303/10000000000) (-9271911/625000000) hwi hi19 (by norm_num)
  have hZ := iadd (63913335323/2000000000) (328589579751/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5169019073/10000000000) (-935172099/2000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (10150484831/10000000000) (11649939003/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-28468897079/10000000000) (-7413172663/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2198864421/2000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (16080361021/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3699161473/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (27500659899/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2198864421/2000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3699161473/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (77/128) (39/64) (3557/256) (1427053/8388608) (2198864421/2000000000) (3699161473/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt150.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt150.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt150.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt150.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1287939273/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3196627633/5000000000) := imul_px (-1287939273/2000000000) (-3196627633/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-256647477/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1216792001/10000000000) := imul_px (-256647477/2000000000) (-1216792001/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (712060727/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1803372367/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-256647477/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1216792001/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp98 rp99 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt153.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt153.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt153.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt153.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1148388203/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-141266117/312500000) := imul_px (-1148388203/2500000000) (-141266117/312500000) hp3 hc3 (by norm_num)
  have hi3 : (1120927587/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2328929291/10000000000) := imul_nn (1120927587/5000000000) (2328929291/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1033249177/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-91377101/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (958617789/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (111213729/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt156.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt156.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt156.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt156.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3924478663/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (999359469/2500000000) := imul_nn (3924478663/10000000000) (999359469/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (779265391/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (412444261/2500000000) := imul_nn (779265391/5000000000) (412444261/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1445614743/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1541833433/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2517148571/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1380957167/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp102 rp103 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt159.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt159.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt159.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt159.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3549707333/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1739436459/5000000000) := imul_px (-3549707333/10000000000) (-1739436459/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1286118927/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-298883997/2500000000) := imul_px (-1286118927/10000000000) (-298883997/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-658477847/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-98801513/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (307757411/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (783189173/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp104 rp105 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt162.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt162.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt162.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt162.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3176419501/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (810723823/2500000000) := imul_nn (3176419501/10000000000) (810723823/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-188290699/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-426266181/5000000000) := imul_px (-188290699/2000000000) (-426266181/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1258970827/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (71192231/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (289576149/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22307687/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp106 rp107 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt165.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt165.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt165.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt165.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-231791593/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-838784101/10000000000) := imul_px (-231791593/2500000000) (-838784101/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (358383003/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2934193623/10000000000) := imul_nn (358383003/1250000000) (2934193623/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (795387641/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2008905139/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3156640173/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3648039607/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp108 rp109 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt168.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt168.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt168.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt168.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-4761619/20000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2300011849/10000000000) := imul_px (-4761619/20000000) (-2300011849/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-785378669/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-740273743/5000000000) := imul_px (-785378669/5000000000) (-740273743/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-395017109/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-29110671/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (317176567/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2167492121/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt171.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt171.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt171.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt171.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (188699251/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (798790643/5000000000) := imul_nn (188699251/1250000000) (798790643/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2124487493/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-510725847/2500000000) := imul_px (-2124487493/10000000000) (-510725847/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (71955979/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (81654661/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-269302329/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (124588733/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt174.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt174.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt174.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt174.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2062044007/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (427586303/2000000000) := imul_nn (2062044007/10000000000) (427586303/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (18627319/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (255776883/2000000000) := imul_nn (18627319/156250000) (255776883/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2781603797/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3444406091/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (326771879/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (350868287/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp114 rp115 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt177.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt177.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt177.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt177.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-684921053/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-602112839/10000000000) := imul_px (-684921053/10000000000) (-602112839/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2175002889/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (69913141/312500000) := imul_nn (2175002889/10000000000) (69913141/312500000) hp11 hs11 (by norm_num)
  have hS11 : (262085343/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (710573313/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2828546647/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (182034683/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp116 rp117 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt180.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt180.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt180.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt180.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-548898577/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-214742527/1000000000) := imul_px (-548898577/2500000000) (-214742527/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (137248069/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (211926543/10000000000) := imul_nn (137248069/10000000000) (211926543/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-24727891/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (347433991/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (741448679/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3852620203/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp118 rp119 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt183.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt183.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt183.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt183.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-110800563/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1025435829/10000000000) := imul_px (-110800563/1000000000) (-1025435829/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-181538097/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-871438571/5000000000) := imul_px (-181538097/1000000000) (-871438571/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-603458597/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-330567847/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (575206873/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2109743061/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp120 rp121 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (468465664223161979/12800000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2717195/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5325/1024) (9205/524288) (by norm_num) hx14
  have hc14r : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841985461/10000000000) := cos_encl2 _ (5325/1024) (isub (2265538203/5000000000) (4841985461/10000000000) (imul_nn (937233949/2000000000) (2343446061/5000000000) pt186.1 hd14.1 (by norm_num)) (imul_nx (-155093339/10000000000) (155093339/10000000000) pt186.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749981377/10000000000) := sin_encl2 _ (5325/1024) (iadd (-8915919759/10000000000) (-8749981377/10000000000) (imul_py (-4416815659/5000000000) (-4416134909/5000000000) pt186.2 hd14.1 (by norm_num)) (imul_px (-82288441/10000000000) (82288441/10000000000) pt186.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841985461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749981377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (222210827/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (60601313/625000000) := imul_nn (222210827/2500000000) (60601313/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-892718821/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1716449183/10000000000) := imul_px (-892718821/5000000000) (-1716449183/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-159036943/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (639053161/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-79377987/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (196646939/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp122 rp123 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6475665/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12611/2048) (18833/1048576) (by norm_num) hx15
  have hc15r : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242983141/1250000000) := cos_encl2 _ (12611/2048) (isub (1979462539/2000000000) (1242983141/1250000000) (imul_nn (9919788797/10000000000) (4960694513/5000000000) pt189.1 hd15.1 (by norm_num)) (imul_nx (-11238051/5000000000) (11238051/5000000000) pt189.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268254923/2500000000) := sin_encl2 _ (12611/2048) (iadd (-1429608711/10000000000) (-268254923/2500000000) (imul_py (-1251415123/10000000000) (-7820083/62500000) pt189.2 hd15.1 (by norm_num)) (imul_px (-44548397/2500000000) (44548397/2500000000) pt189.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1242983141/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-268254923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (930289401/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (954651809/5000000000) := imul_nn (930289401/5000000000) (954651809/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-17156037/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-201715127/10000000000) := imul_px (-17156037/625000000) (-201715127/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (385626229/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2548356779/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-113690061/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (191578751/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp234 rp235 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (19686766222256897621/512000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (197027/262144) (206685/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1577/2048) (4829/262144) (by norm_num) hx16
  have hc16r : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (913401199/1250000000) := cos_encl2 _ (1577/2048) (isub (3524756907/5000000000) (913401199/1250000000) (imul_nn (287110107/400000000) (7178970731/10000000000) pt192.1 hd16.1 (by norm_num)) (imul_px (-128238861/10000000000) (128238861/10000000000) pt192.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1418747533/2000000000) := sin_encl2 _ (1577/2048) (iadd (3414033191/5000000000) (1418747533/2000000000) (imul_nn (1392062289/2000000000) (3480746301/5000000000) pt192.2 hd16.1 (by norm_num)) (imul_px (-132245063/10000000000) (132245063/10000000000) pt192.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (913401199/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1418747533/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1273476573/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (269787137/2000000000) := imul_nn (1273476573/10000000000) (269787137/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (616736331/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1309528043/10000000000) := imul_nn (616736331/5000000000) (1309528043/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2815981489/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (243580779/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (161976087/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (750553397/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1522379869/10000000000) (-1077992913/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (4492621897/10000000000) (20837385277/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (1273476573/625000000) (269787137/125000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (5836466799/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (10335590831/2500000000) := iadd (5836466799/2500000000) (10335590831/2500000000) (iadd (742560507/2500000000) (4939848091/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19526246643/5000000000) (54099671611/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-293184921/5000000000) (-124012941/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (616736331/312500000) (1309528043/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (18224057539/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (34950478861/10000000000) := isub (18224057539/10000000000) (34950478861/10000000000) (isub (39176506227/10000000000) (54686041453/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-263464001/5000000000) (-1950011/40000000) hM hr16 (by norm_num)
  have u2 := imul_nn (17106001243/10000000000) (18178014031/10000000000) hT hi16 (by norm_num)
  have hY := iadd (16579073241/10000000000) (17690511281/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4415195511/2500000000) (1872504521/1000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-63941799/1250000000) (-472188753/10000000000) hM hi16 (by norm_num)
  have hYI := isub (18132970797/10000000000) (9618289801/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1929329016209/10000000000) (-385118501663/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15168304443/5000000000) (3253440857/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-8132939869/312500000) (-957889433/39062500) hw hr16 (by norm_num)
  have g2 := imul_nn (3741937771/10000000000) (4260472039/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-256512138037/10000000000) (-240959222809/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (482912009/1250000000) (548585309/1250000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-25265104509/1000000000) (-47503314343/2000000000) hw hi16 (by norm_num)
  have hZI := isub (241379867787/10000000000) (128519863781/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3291152709/2500000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (993682211/312500000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9862954549/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (5444548409/2000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3291152709/2500000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9862954549/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (39/64) (79/128) (28429/2048) (3097131/16777216) (3291152709/2500000000) (9862954549/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp124 rp125 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt150.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt150.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt150.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt150.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6404918237/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6358728081/10000000000) := imul_px (-6404918237/10000000000) (-6358728081/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-79769197/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-605110319/5000000000) := imul_px (-79769197/625000000) (-605110319/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3595081763/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3641271919/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-79769197/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-605110319/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp126 rp127 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt153.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt153.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt153.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt153.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-910859149/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4481882119/10000000000) := imul_px (-910859149/2000000000) (-4481882119/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (555673909/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (92361039/400000000) := imul_nn (555673909/2500000000) (92361039/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-479606991/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-4203051/50000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (236597121/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1098805337/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp128 rp129 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt156.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt156.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt156.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt156.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (12131889/31250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (790875499/2000000000) := imul_nn (12131889/31250000) (790875499/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (192717801/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (816002827/5000000000) := imul_nn (192717801/1250000000) (816002827/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1461495249/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (622753459/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (622032723/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2730810991/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt159.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt159.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt159.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt159.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-701070737/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-687080937/2000000000) := imul_px (-701070737/2000000000) (-687080937/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1270048851/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-147574733/1250000000) := imul_px (-1270048851/10000000000) (-147574733/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-582363187/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-32163739/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1218082041/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1550213127/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp132 rp133 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt162.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt162.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt162.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt162.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (97883293/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1598908557/5000000000) := imul_nn (97883293/312500000) (1598908557/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-92836673/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-420340827/5000000000) := imul_px (-92836673/1000000000) (-420340827/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2549902189/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (719044931/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (289715311/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (709531473/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp134 rp135 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt165.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt165.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt165.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt165.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-913177639/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-10326613/125000000) := imul_px (-913177639/10000000000) (-10326613/125000000) hp7 hc7 (by norm_num)
  have hi7 : (1411903759/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2889923627/10000000000) := imul_nn (1411903759/5000000000) (2889923627/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (32734491/200000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (512512671/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3113522829/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (35994551/100000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp136 rp137 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt168.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt168.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt168.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt168.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-585611067/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2262948111/10000000000) := imul_px (-585611067/2500000000) (-2262948111/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-772722791/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1456689077/10000000000) := imul_px (-772722791/5000000000) (-1456689077/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-352859859/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-212897427/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1568077247/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2142766023/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp138 rp139 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt171.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt171.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt171.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt171.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (741950953/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (785195659/5000000000) := imul_nn (741950953/5000000000) (785195659/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1044164933/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2008134779/10000000000) := imul_px (-1044164933/5000000000) (-2008134779/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (194545547/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1357493891/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-520252619/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (33657811/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp140 rp141 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt174.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt174.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt174.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt174.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2025281489/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2099816039/10000000000) := imul_nn (2025281489/10000000000) (2099816039/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (292723641/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (314021051/2500000000) := imul_nn (292723641/2500000000) (314021051/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2803463677/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (345730993/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (130128389/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (173839431/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp142 rp143 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt177.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt177.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt177.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt177.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-672209443/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-590938163/10000000000) := imul_px (-672209443/10000000000) (-590938163/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1067318389/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1097849707/5000000000) := imul_nn (1067318389/5000000000) (1097849707/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1065627117/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2866371767/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2785278723/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1793207431/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp144 rp145 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt180.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt180.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt180.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt180.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1076690613/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-421227741/2000000000) := imul_px (-1076690613/5000000000) (-421227741/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (134609327/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (207851987/10000000000) := imul_nn (134609327/10000000000) (207851987/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1382937/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (380116531/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (58397761/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3794266849/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp146 rp147 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt183.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt183.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt183.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt183.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1086023523/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-201018397/2000000000) := imul_px (-1086023523/10000000000) (-201018397/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1779364999/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-106768739/625000000) := imul_px (-1779364999/10000000000) (-106768739/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-221630103/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-244858923/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1140523051/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (83438681/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp148 rp149 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (468465664223161979/12800000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2717195/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5325/1024) (9205/524288) (by norm_num) hx14
  have hc14r : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841985461/10000000000) := cos_encl2 _ (5325/1024) (isub (2265538203/5000000000) (4841985461/10000000000) (imul_nn (937233949/2000000000) (2343446061/5000000000) pt186.1 hd14.1 (by norm_num)) (imul_nx (-155093339/10000000000) (155093339/10000000000) pt186.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749981377/10000000000) := sin_encl2 _ (5325/1024) (iadd (-8915919759/10000000000) (-8749981377/10000000000) (imul_py (-4416815659/5000000000) (-4416134909/5000000000) pt186.2 hd14.1 (by norm_num)) (imul_px (-82288441/10000000000) (82288441/10000000000) pt186.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841985461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749981377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (435352461/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (18996691/200000000) := imul_nn (435352461/5000000000) (18996691/200000000) hp14 hc14 (by norm_num)
  have hi14 : (-437250829/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1681422067/10000000000) := imul_px (-437250829/2500000000) (-1681422067/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-237445593/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (704975627/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-121696053/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (202272479/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp236 rp237 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6475665/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12611/2048) (18833/1048576) (by norm_num) hx15
  have hc15r : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242983141/1250000000) := cos_encl2 _ (12611/2048) (isub (1979462539/2000000000) (1242983141/1250000000) (imul_nn (9919788797/10000000000) (4960694513/5000000000) pt189.1 hd15.1 (by norm_num)) (imul_nx (-11238051/5000000000) (11238051/5000000000) pt189.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268254923/2500000000) := sin_encl2 _ (12611/2048) (iadd (-1429608711/10000000000) (-268254923/2500000000) (imul_py (-1251415123/10000000000) (-7820083/62500000) pt189.2 hd15.1 (by norm_num)) (imul_px (-44548397/2500000000) (44548397/2500000000) pt189.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1242983141/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-268254923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1821628951/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (934666539/5000000000) := imul_nn (1821628951/10000000000) (934666539/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-268750111/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-197492369/10000000000) := imul_px (-268750111/10000000000) (-197492369/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (792091679/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (514861741/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-109653797/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (207052589/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-61592347/625000000) (-594068759/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-761071239/625000000) (718542243/2500000000) hT hI15 (by norm_num)
  have e3 := icmul (5464886853/2000000000) (2803999617/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (14161816889/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (30320096383/10000000000) := iadd (14161816889/10000000000) (30320096383/10000000000) (iadd (-411331793/312500000) (2280100213/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (21969714713/10000000000) (35734874109/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-990779/125000000) (167907377/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-806250333/2000000000) (-592477107/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (12298142747/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (19922694047/5000000000) := isub (12298142747/5000000000) (19922694047/5000000000) (isub (21633899959/10000000000) (35814136429/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-715604069/10000000000) (-85388857/1250000000) hM hr15 (by norm_num)
  have u2 := imul_px (-932653431/2500000000) (-1369428287/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-4446217793/10000000000) (-342196743/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25262649153/10000000000) (12974431171/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (37029819/5000000000) (51440451/5000000000) hM hi15 (by norm_num)
  have hYI := isub (25159768251/10000000000) (1617175169/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-964655352831/5000000000) (-1925574197769/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (32503509521/10000000000) (34703369141/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-22540776999/625000000) (-70153634119/2000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-932653431/10000000000) (-641919509/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-72317017083/2000000000) (-43926261263/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1184186679/2000000000) (3243607793/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (38028621/10000000) (51850246631/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-11482328309/2500000000) (-15770702707/5000000000) g3 g4 (by norm_num)
  have hPR2 : (13863994573/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (15295463501/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1140372129/1000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (27090273939/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13863994573/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1140372129/1000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (79/128) (5/8) (28429/2048) (3153925/16777216) (13863994573/10000000000) (1140372129/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H_c35
end EM

#print axioms EM.RB2_H_c35.tile0
#print axioms EM.RB2_H_c35.tile1
#print axioms EM.RB2_H_c35.tile2
#print axioms EM.RB2_H_c35.tile3
#print axioms EM.RB2_H_c35.tile4
#print axioms EM.RB2_H_c35.tile5
#print axioms EM.RB2_H_c35.tile6
#print axioms EM.RB2_H_c35.tile7
#print axioms EM.RB2_H_c35.tile8
#print axioms EM.RB2_H_c35.tile9
