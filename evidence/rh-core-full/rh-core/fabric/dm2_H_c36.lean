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
namespace RB2_H_c36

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

theorem logb25 : (402359478108407/125000000000000) ≤ Real.log (((25:ℕ)):ℝ) ∧ Real.log (((25:ℕ)):ℝ) ≤ (3218875824869099/1000000000000000) :=
  log_next 24 (by norm_num) 40 (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) (402359478108407/125000000000000) (3218875824869099/1000000000000000) logb24.1 logb24.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb26 : (3258096538020537/1000000000000000) ≤ Real.log (((26:ℕ)):ℝ) ∧ Real.log (((26:ℕ)):ℝ) ≤ (3258096538022381/1000000000000000) :=
  log_next 25 (by norm_num) 40 (402359478108407/125000000000000) (3218875824869099/1000000000000000) (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) logb25.1 logb25.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb27 : (411979608250423/125000000000000) ≤ Real.log (((27:ℕ)):ℝ) ∧ Real.log (((27:ℕ)):ℝ) ≤ (3295836866005229/1000000000000000) :=
  log_next 26 (by norm_num) 40 (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) (411979608250423/125000000000000) (3295836866005229/1000000000000000) logb26.1 logb26.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb28 : (1666102255087129/500000000000000) ≤ Real.log (((28:ℕ)):ℝ) ∧ Real.log (((28:ℕ)):ℝ) ≤ (416525563772013/125000000000000) :=
  log_next 27 (by norm_num) 40 (411979608250423/125000000000000) (3295836866005229/1000000000000000) (1666102255087129/500000000000000) (416525563772013/125000000000000) logb27.1 logb27.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb29 : (420911978748191/125000000000000) ≤ Real.log (((29:ℕ)):ℝ) ∧ Real.log (((29:ℕ)):ℝ) ≤ (26938366639899/8000000000000) :=
  log_next 28 (by norm_num) 40 (1666102255087129/500000000000000) (416525563772013/125000000000000) (420911978748191/125000000000000) (26938366639899/8000000000000) logb28.1 logb28.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb30 : (3401197381661209/1000000000000000) ≤ Real.log (((30:ℕ)):ℝ) ∧ Real.log (((30:ℕ)):ℝ) ≤ (3401197381663057/1000000000000000) :=
  log_next 29 (by norm_num) 40 (420911978748191/125000000000000) (26938366639899/8000000000000) (3401197381661209/1000000000000000) (3401197381663057/1000000000000000) logb29.1 logb29.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb31 : (3433987204484199/1000000000000000) ≤ Real.log (((31:ℕ)):ℝ) ∧ Real.log (((31:ℕ)):ℝ) ≤ (107312100140189/31250000000000) :=
  log_next 30 (by norm_num) 40 (3401197381661209/1000000000000000) (3401197381663057/1000000000000000) (3433987204484199/1000000000000000) (107312100140189/31250000000000) logb30.1 logb30.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb32 : (3465735902798779/1000000000000000) ≤ Real.log (((32:ℕ)):ℝ) ∧ Real.log (((32:ℕ)):ℝ) ≤ (3465735902800629/1000000000000000) :=
  log_next 31 (by norm_num) 40 (3433987204484199/1000000000000000) (107312100140189/31250000000000) (3465735902798779/1000000000000000) (3465735902800629/1000000000000000) logb31.1 logb31.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb33 : (874126890366383/250000000000000) ≤ Real.log (((33:ℕ)):ℝ) ∧ Real.log (((33:ℕ)):ℝ) ≤ (3496507561467383/1000000000000000) :=
  log_next 32 (by norm_num) 40 (3465735902798779/1000000000000000) (3465735902800629/1000000000000000) (874126890366383/250000000000000) (3496507561467383/1000000000000000) logb32.1 logb32.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-9797336209/10000000000) ≤ Real.cos (6847/2048) ∧ Real.cos (6847/2048) ≤ (-612333513/625000000)) ∧ ((-2003048483/10000000000) ≤ Real.sin (6847/2048) ∧ Real.sin (6847/2048) ≤ (-1001524241/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (79/128) 79 128 (5468873/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 78 128 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1125191791/1250000000) ≤ Real.cos (5511/2048) ∧ Real.cos (5511/2048) ≤ (-9001534327/10000000000)) ∧ ((435572953/1000000000) ≤ Real.sin (5511/2048) ∧ Real.sin (5511/2048) ≤ (4355729531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (79/128) 79 128 (8516213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 78 128 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4598814643/5000000000) ≤ Real.cos (413/1024) ∧ Real.cos (413/1024) ≤ (9197629287/10000000000)) ∧ ((981186001/2500000000) ≤ Real.sin (413/1024) ∧ Real.sin (413/1024) ≤ (784948801/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (79/128) 79 128 (891345/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 78 128 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-935597493/1000000000) ≤ Real.cos (7173/2048) ∧ Real.cos (7173/2048) ≤ (-9355974929/10000000000)) ∧ ((-3530684513/10000000000) ≤ Real.sin (7173/2048) ∧ Real.sin (7173/2048) ≤ (-110333891/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (79/128) 79 128 (3106663/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 78 128 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4845789781/5000000000) ≤ Real.cos (6179/1024) ∧ Real.cos (6179/1024) ≤ (9691579563/10000000000)) ∧ ((-2464403697/10000000000) ≤ Real.sin (6179/1024) ∧ Real.sin (6179/1024) ≤ (-154025231/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (79/128) 79 128 (86751/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 78 128 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3157941493/10000000000) ≤ Real.cos (3875/2048) ∧ Real.cos (3875/2048) ≤ (-789485373/2500000000)) ∧ ((2372069317/2500000000) ≤ Real.sin (3875/2048) ∧ Real.sin (3875/2048) ≤ (9488277269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (79/128) 79 128 (2524095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 78 128 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-514067587/625000000) ≤ Real.cos (7673/2048) ∧ Real.cos (7673/2048) ≤ (-8225081391/10000000000)) ∧ ((-2843766697/5000000000) ≤ Real.sin (7673/2048) ∧ Real.sin (7673/2048) ≤ (-5687533393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (79/128) 79 128 (36319/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 78 128 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((6209352241/10000000000) ≤ Real.cos (11023/2048) ∧ Real.cos (11023/2048) ≤ (3104676121/5000000000)) ∧ ((-1959654701/2500000000) ≤ Real.sin (11023/2048) ∧ Real.sin (11023/2048) ≤ (-7838618803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (79/128) 79 128 (4322879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 78 128 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1057731/1250000) ≤ Real.cos (1151/2048) ∧ Real.cos (1151/2048) ≤ (8461848001/10000000000)) ∧ ((5328895609/10000000000) ≤ Real.sin (1151/2048) ∧ Real.sin (1151/2048) ≤ (532889561/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (79/128) 79 128 (4050719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 78 128 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (79/128) 79 128 (3819311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 78 128 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9988789913/10000000000) ≤ Real.cos (6337/2048) ∧ Real.cos (6337/2048) ≤ (-1248598739/1250000000)) ∧ ((473366761/10000000000) ≤ Real.sin (6337/2048) ∧ Real.sin (6337/2048) ≤ (236683381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (79/128) 79 128 (3619615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 78 128 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1212436871/2500000000) ≤ Real.cos (4307/1024) ∧ Real.cos (4307/1024) ≤ (-4849747483/10000000000)) ∧ ((-2186320387/2500000000) ≤ Real.sin (4307/1024) ∧ Real.sin (4307/1024) ≤ (-8745281547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (79/128) 79 128 (1722573/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 78 128 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((4994489391/10000000000) ≤ Real.cos (5361/1024) ∧ Real.cos (5361/1024) ≤ (312155587/625000000)) ∧ ((-8663433253/10000000000) ≤ Real.sin (5361/1024) ∧ Real.sin (5361/1024) ≤ (-2165858313/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (79/128) 79 128 (205695/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 78 128 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2489920907/2500000000) ≤ Real.cos (3171/512) ∧ Real.cos (3171/512) ≤ (9959683629/10000000000)) ∧ ((-448525923/5000000000) ≤ Real.sin (3171/512) ∧ Real.sin (3171/512) ≤ (-179410369/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (79/128) 79 128 (385/2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 78 128 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((6919276899/10000000000) ≤ Real.cos (413/512) ∧ Real.cos (413/512) ≤ (69192769/100000000)) ∧ ((7219668079/10000000000) ≤ Real.sin (413/512) ∧ Real.sin (413/512) ≤ (90245851/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (79/128) 79 128 (3030761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 78 128 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-775631913/10000000000) ≤ Real.cos (211/128) ∧ Real.cos (211/128) ≤ (-96953989/1250000000)) ∧ ((9969874379/10000000000) ≤ Real.sin (211/128) ∧ Real.sin (211/128) ≤ (498493719/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (79/128) 79 128 (2919455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2984801/16777216) :=
  rpow_hi 17 (by norm_num) (39/64) 78 128 (2984801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 80 128 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (10937751/16777216) :=
  rpow_hi 2 (by norm_num) (79/128) 79 128 (10937751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 80 128 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((3:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4258109/8388608) :=
  rpow_hi 3 (by norm_num) (79/128) 79 128 (4258109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 80 128 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (7130765/16777216) :=
  rpow_hi 4 (by norm_num) (79/128) 79 128 (7130765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 80 128 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((5:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (6213331/16777216) :=
  rpow_hi 5 (by norm_num) (79/128) 79 128 (6213331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 80 128 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5552069/16777216) :=
  rpow_hi 6 (by norm_num) (79/128) 79 128 (5552069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 80 128 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5048195/16777216) :=
  rpow_hi 7 (by norm_num) (79/128) 79 128 (5048195/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 80 128 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((8:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4648837/16777216) :=
  rpow_hi 8 (by norm_num) (79/128) 79 128 (4648837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 80 128 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((9:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1080721/4194304) :=
  rpow_hi 9 (by norm_num) (79/128) 79 128 (1080721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 80 128 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1012681/4194304) :=
  rpow_hi 10 (by norm_num) (79/128) 79 128 (1012681/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 80 128 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((11:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (954829/4194304) :=
  rpow_hi 11 (by norm_num) (79/128) 79 128 (954829/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 80 128 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((12:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (904905/4194304) :=
  rpow_hi 12 (by norm_num) (79/128) 79 128 (904905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 80 128 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((13:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3445151/16777216) :=
  rpow_hi 13 (by norm_num) (79/128) 79 128 (3445151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 80 128 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((14:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3291125/16777216) :=
  rpow_hi 14 (by norm_num) (79/128) 79 128 (3291125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 80 128 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((15:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3153925/16777216) :=
  rpow_hi 15 (by norm_num) (79/128) 79 128 (3153925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 80 128 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((16:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1515383/8388608) :=
  rpow_hi 16 (by norm_num) (79/128) 79 128 (1515383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 17 (by norm_num) (5/8) 80 128 (2855545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((17:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (729865/4194304) :=
  rpow_hi 17 (by norm_num) (79/128) 79 128 (729865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-9783414687/10000000000) ≤ Real.cos (6861/2048) ∧ Real.cos (6861/2048) ≤ (-4891707343/5000000000)) ∧ ((-2069975139/10000000000) ≤ Real.sin (6861/2048) ∧ Real.sin (6861/2048) ≤ (-1034987569/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-4524941269/5000000000) ≤ Real.cos (2767/1024) ∧ Real.cos (2767/1024) ≤ (-9049882537/10000000000)) ∧ ((531795691/1250000000) ≤ Real.sin (2767/1024) ∧ Real.sin (2767/1024) ≤ (4254365529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((9143112751/10000000000) ≤ Real.cos (427/1024) ∧ Real.cos (427/1024) ≤ (571444547/625000000)) ∧ ((4050122123/10000000000) ≤ Real.sin (427/1024) ∧ Real.sin (427/1024) ≤ (1012530531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((486725923/500000000) ≤ Real.cos (12395/2048) ∧ Real.cos (12395/2048) ≤ (9734518461/10000000000)) ∧ ((-457783807/2000000000) ≤ Real.sin (12395/2048) ∧ Real.sin (12395/2048) ≤ (-1144459517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-417255371/1250000000) ≤ Real.cos (1957/1024) ∧ Real.cos (1957/1024) ≤ (-3338042967/10000000000)) ∧ ((1885284797/2000000000) ≤ Real.sin (1957/1024) ∧ Real.sin (1957/1024) ≤ (4713211993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-8106721147/10000000000) ≤ Real.cos (7715/2048) ∧ Real.cos (7715/2048) ≤ (-4053360573/5000000000)) ∧ ((-1171000807/2000000000) ≤ Real.sin (7715/2048) ∧ Real.sin (7715/2048) ≤ (-2927502017/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((1275262823/2000000000) ≤ Real.cos (11067/2048) ∧ Real.cos (11067/2048) ≤ (1594078529/2500000000)) ∧ ((-1540683203/2000000000) ≤ Real.sin (11067/2048) ∧ Real.sin (11067/2048) ≤ (-3851708007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((1667467311/2000000000) ≤ Real.cos (599/1024) ∧ Real.cos (599/1024) ≤ (2084334139/2500000000)) ∧ ((110433363/200000000) ≤ Real.sin (599/1024) ∧ Real.sin (599/1024) ≤ (5521668151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-3324231153/10000000000) ≤ Real.cos (3911/2048) ∧ Real.cos (3911/2048) ≤ (-207764447/625000000)) ∧ ((9431303581/10000000000) ≤ Real.sin (3911/2048) ∧ Real.sin (3911/2048) ≤ (4715651791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-9997368827/10000000000) ≤ Real.cos (6387/2048) ∧ Real.cos (6387/2048) ≤ (-4998684413/5000000000)) ∧ ((114691489/5000000000) ≤ Real.sin (6387/2048) ∧ Real.sin (6387/2048) ≤ (229382979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((1304248047/2500000000) ≤ Real.cos (10775/2048) ∧ Real.cos (10775/2048) ≤ (5216992189/10000000000)) ∧ ((-8531294891/10000000000) ≤ Real.sin (10775/2048) ∧ Real.sin (10775/2048) ≤ (-853129489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((1679825539/2500000000) ≤ Real.cos (427/512) ∧ Real.cos (427/512) ≤ (6719302157/10000000000)) ∧ ((3703072323/5000000000) ≤ Real.sin (427/512) ∧ Real.sin (427/512) ≤ (7406144647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-526388777/5000000000) ≤ Real.cos (3433/2048) ∧ Real.cos (3433/2048) ≤ (-1052777553/10000000000)) ∧ ((9944428561/10000000000) ≤ Real.sin (3433/2048) ∧ Real.sin (3433/2048) ≤ (4972214281/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-7832689711/10000000000) ≤ Real.cos (1265/512) ∧ Real.cos (1265/512) ≤ (-783268971/1000000000)) ∧ ((621682973/1000000000) ≤ Real.sin (1265/512) ∧ Real.sin (1265/512) ≤ (6216829731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((-9967555653/10000000000) ≤ Real.cos (6599/2048) ∧ Real.cos (6599/2048) ≤ (-2491888913/2500000000)) ∧ ((-804881559/10000000000) ≤ Real.sin (6599/2048) ∧ Real.sin (6599/2048) ≤ (-402440779/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 65 128 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 64 128 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((-989455651/10000000000) ≤ Real.cos (1181/256) ∧ Real.cos (1181/256) ≤ (-19789113/200000000)) ∧ ((-2487732119/2500000000) ≤ Real.sin (1181/256) ∧ Real.sin (1181/256) ≤ (-398037139/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 65 128 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 64 128 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((5204489581/10000000000) ≤ Real.cos (2693/512) ∧ Real.cos (2693/512) ≤ (2602244791/5000000000)) ∧ ((-4269463907/5000000000) ≤ Real.sin (2693/512) ∧ Real.sin (2693/512) ≤ (-8538927813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 65 128 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 64 128 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((9188090319/10000000000) ≤ Real.cos (12037/2048) ∧ Real.cos (12037/2048) ≤ (114851129/125000000)) ∧ ((-157880949/400000000) ≤ Real.sin (12037/2048) ∧ Real.sin (12037/2048) ≤ (-986755931/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 65 128 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 64 128 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((4914177539/5000000000) ≤ Real.cos (95/512) ∧ Real.cos (95/512) ≤ (9828355079/10000000000)) ∧ ((461210123/2500000000) ≤ Real.sin (95/512) ∧ Real.sin (95/512) ≤ (1844840493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 65 128 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 64 128 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-4887111839/5000000000) ≤ Real.cos (3435/1024) ∧ Real.cos (3435/1024) ≤ (-9774223677/10000000000)) ∧ ((-1056474267/5000000000) ≤ Real.sin (3435/1024) ∧ Real.sin (3435/1024) ≤ (-2112948533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((1138143181/1250000000) ≤ Real.cos (873/2048) ∧ Real.cos (873/2048) ≤ (9105145449/10000000000)) ∧ ((4134770413/10000000000) ≤ Real.sin (873/2048) ∧ Real.sin (873/2048) ≤ (2067385207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-4629819707/5000000000) ≤ Real.cos (7227/2048) ∧ Real.cos (7227/2048) ≤ (-9259639413/10000000000)) ∧ ((-3776119429/10000000000) ≤ Real.sin (7227/2048) ∧ Real.sin (7227/2048) ≤ (-944029857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((9760672707/10000000000) ≤ Real.cos (12419/2048) ∧ Real.cos (12419/2048) ≤ (2440168177/2500000000)) ∧ ((-543672023/2500000000) ≤ Real.sin (12419/2048) ∧ Real.sin (12419/2048) ≤ (-2174688091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-1605183423/2000000000) ≤ Real.cos (7743/2048) ∧ Real.cos (7743/2048) ≤ (-4012958557/5000000000)) ∧ ((-298264373/500000000) ≤ Real.sin (7743/2048) ∧ Real.sin (7743/2048) ≤ (-5965287459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((1622117249/2500000000) ≤ Real.cos (11097/2048) ∧ Real.cos (11097/2048) ≤ (6488468997/10000000000)) ∧ ((-1521837969/2000000000) ≤ Real.sin (11097/2048) ∧ Real.sin (11097/2048) ≤ (-1902297461/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((8252804701/10000000000) ≤ Real.cos (1229/2048) ∧ Real.cos (1229/2048) ≤ (4126402351/5000000000)) ∧ ((2823615349/5000000000) ≤ Real.sin (1229/2048) ∧ Real.sin (1229/2048) ≤ (5647230699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-1735591747/5000000000) ≤ Real.cos (3943/2048) ∧ Real.cos (3943/2048) ≤ (-3471183493/10000000000)) ∧ ((2344553331/2500000000) ≤ Real.sin (3943/2048) ∧ Real.sin (3943/2048) ≤ (375128533/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-9999799103/10000000000) ≤ Real.cos (6421/2048) ∧ Real.cos (6421/2048) ≤ (-4999899551/5000000000)) ∧ ((7923381/1250000000) ≤ Real.sin (6421/2048) ∧ Real.sin (6421/2048) ≤ (63387049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-4478346641/10000000000) ≤ Real.cos (2175/512) ∧ Real.cos (2175/512) ≤ (-55979333/125000000)) ∧ ((-8941163871/10000000000) ≤ Real.sin (2175/512) ∧ Real.sin (2175/512) ≤ (-894116387/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((4994849723/5000000000) ≤ Real.cos (12775/2048) ∧ Real.cos (12775/2048) ≤ (9989699447/10000000000)) ∧ ((-453767519/10000000000) ≤ Real.sin (12775/2048) ∧ Real.sin (12775/2048) ≤ (-226883759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((6584410473/10000000000) ≤ Real.cos (1745/2048) ∧ Real.cos (1745/2048) ≤ (3292205237/5000000000)) ∧ ((3763161527/5000000000) ≤ Real.sin (1745/2048) ∧ Real.sin (1745/2048) ≤ (1505264611/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-124194667/1000000000) ≤ Real.cos (217/128) ∧ Real.cos (217/128) ≤ (-1241946669/10000000000)) ∧ ((62016117/62500000) ≤ Real.sin (217/128) ∧ Real.sin (217/128) ≤ (9922578721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-7949649291/10000000000) ≤ Real.cos (5099/2048) ∧ Real.cos (5099/2048) ≤ (-794964929/1000000000)) ∧ ((3033276947/5000000000) ≤ Real.sin (5099/2048) ∧ Real.sin (5099/2048) ≤ (1213310779/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-9949935209/10000000000) ≤ Real.cos (6639/2048) ∧ Real.cos (6639/2048) ≤ (-1243741901/1250000000)) ∧ ((-999394489/10000000000) ≤ Real.sin (6639/2048) ∧ Real.sin (6639/2048) ≤ (-124924311/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-6873245129/10000000000) ≤ Real.cos (8099/2048) ∧ Real.cos (8099/2048) ≤ (-859155641/1250000000)) ∧ ((-7263504761/10000000000) ≤ Real.sin (8099/2048) ∧ Real.sin (8099/2048) ≤ (-181587619/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-790057763/10000000000) ≤ Real.cos (9489/2048) ∧ Real.cos (9489/2048) ≤ (-395028881/5000000000)) ∧ ((-9968741583/10000000000) ≤ Real.sin (9489/2048) ∧ Real.sin (9489/2048) ≤ (-4984370791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((336156103/625000000) ≤ Real.cos (5407/1024) ∧ Real.cos (5407/1024) ≤ (5378497649/10000000000)) ∧ ((-8430407051/10000000000) ≤ Real.sin (5407/1024) ∧ Real.sin (5407/1024) ≤ (-168608141/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((1158387177/1250000000) ≤ Real.cos (12079/2048) ∧ Real.cos (12079/2048) ≤ (9267097417/10000000000)) ∧ ((-3757779327/10000000000) ≤ Real.sin (12079/2048) ∧ Real.sin (12079/2048) ≤ (-1878889663/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((4893728607/5000000000) ≤ Real.cos (423/2048) ∧ Real.cos (423/2048) ≤ (1957491443/2000000000)) ∧ ((1025387887/5000000000) ≤ Real.sin (423/2048) ∧ Real.sin (423/2048) ≤ (82031031/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((1787077253/2500000000) ≤ Real.cos (793/1024) ∧ Real.cos (793/1024) ≤ (7148309013/10000000000)) ∧ ((6992973491/10000000000) ≤ Real.sin (793/1024) ∧ Real.sin (793/1024) ≤ (1748243373/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 65 128 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 64 128 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((2483457297/10000000000) ≤ Real.cos (2703/2048) ∧ Real.cos (2703/2048) ≤ (1241728649/5000000000)) ∧ ((1937342921/2000000000) ≤ Real.sin (2703/2048) ∧ Real.sin (2703/2048) ≤ (4843357303/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 65 128 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 64 128 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 66 128 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 65 128 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 66 128 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 65 128 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 66 128 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 65 128 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 66 128 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 65 128 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 66 128 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 65 128 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 66 128 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 65 128 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 66 128 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 65 128 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt226 : ((-976379007/1000000000) ≤ Real.cos (215/64) ∧ Real.cos (215/64) ≤ (-9763790069/10000000000)) ∧ ((-1080324429/5000000000) ≤ Real.sin (215/64) ∧ Real.sin (215/64) ≤ (-2160648857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-364368629/400000000) ≤ Real.cos (5563/2048) ∧ Real.cos (5563/2048) ≤ (-2277303931/2500000000)) ∧ ((2062897773/5000000000) ≤ Real.sin (5563/2048) ∧ Real.sin (5563/2048) ≤ (4125795547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((9068453487/10000000000) ≤ Real.cos (891/2048) ∧ Real.cos (891/2048) ≤ (566778343/625000000)) ∧ ((33717083/80000000) ≤ Real.sin (891/2048) ∧ Real.sin (891/2048) ≤ (263414711/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-115231777/125000000) ≤ Real.cos (7249/2048) ∧ Real.cos (7249/2048) ≤ (-9218542159/10000000000)) ∧ ((-3875368429/10000000000) ≤ Real.sin (7249/2048) ∧ Real.sin (7249/2048) ≤ (-968842107/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((1957097309/2000000000) ≤ Real.cos (12443/2048) ∧ Real.cos (12443/2048) ≤ (4892743273/5000000000)) ∧ ((-257519813/1250000000) ≤ Real.sin (12443/2048) ∧ Real.sin (12443/2048) ≤ (-2060158503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-3580843571/10000000000) ≤ Real.cos (3967/2048) ∧ Real.cos (3967/2048) ≤ (-358084357/1000000000)) ∧ ((466844619/500000000) ≤ Real.sin (3967/2048) ∧ Real.sin (3967/2048) ≤ (9336892381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-79436129/100000000) ≤ Real.cos (7771/2048) ∧ Real.cos (7771/2048) ≤ (-7943612899/10000000000)) ∧ ((-607445587/1000000000) ≤ Real.sin (7771/2048) ∧ Real.sin (7771/2048) ≤ (-6074455869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((6599231627/10000000000) ≤ Real.cos (11127/2048) ∧ Real.cos (11127/2048) ≤ (1649807907/2500000000)) ∧ ((-1878332737/2500000000) ≤ Real.sin (11127/2048) ∧ Real.sin (11127/2048) ≤ (-7513330947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((4083190999/5000000000) ≤ Real.cos (315/512) ∧ Real.cos (315/512) ≤ (8166381999/10000000000)) ∧ ((5771499377/10000000000) ≤ Real.sin (315/512) ∧ Real.sin (315/512) ≤ (2885749689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-14147813/39062500) ≤ Real.cos (497/256) ∧ Real.cos (497/256) ≤ (-3621840127/10000000000)) ∧ ((1864213229/2000000000) ≤ Real.sin (497/256) ∧ Real.sin (497/256) ≤ (4660533073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-4999736689/5000000000) ≤ Real.cos (6455/2048) ∧ Real.cos (6455/2048) ≤ (-9999473377/10000000000)) ∧ ((-102626351/10000000000) ≤ Real.sin (6455/2048) ∧ Real.sin (6455/2048) ≤ (-2052527/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-2162448511/5000000000) ≤ Real.cos (8735/2048) ∧ Real.cos (8735/2048) ≤ (-4324897021/10000000000)) ∧ ((-2254097183/2500000000) ≤ Real.sin (8735/2048) ∧ Real.sin (8735/2048) ≤ (-9016388731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((5509560857/10000000000) ≤ Real.cos (5423/1024) ∧ Real.cos (5423/1024) ≤ (2754780429/5000000000)) ∧ ((-2086335591/2500000000) ≤ Real.sin (5423/1024) ∧ Real.sin (5423/1024) ≤ (-8345342363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((9996266699/10000000000) ≤ Real.cos (3203/512) ∧ Real.cos (3203/512) ≤ (99962667/100000000)) ∧ ((-68306329/2500000000) ≤ Real.sin (3203/512) ∧ Real.sin (3203/512) ≤ (-54645063/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((6443636517/10000000000) ≤ Real.cos (1783/2048) ∧ Real.cos (1783/2048) ≤ (3221818259/5000000000)) ∧ ((59743689/78125000) ≤ Real.sin (1783/2048) ∧ Real.sin (1783/2048) ≤ (7647192193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-1425832673/10000000000) ≤ Real.cos (1755/1024) ∧ Real.cos (1755/1024) ≤ (-44557271/312500000)) ∧ ((1237228513/1250000000) ≤ Real.sin (1755/1024) ∧ Real.sin (1755/1024) ≤ (1979565621/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-8063726139/10000000000) ≤ Real.cos (2569/1024) ∧ Real.cos (2569/1024) ≤ (-4031863069/5000000000)) ∧ ((5914078183/10000000000) ≤ Real.sin (2569/1024) ∧ Real.sin (2569/1024) ≤ (739259773/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-9928519287/10000000000) ≤ Real.cos (6679/2048) ∧ Real.cos (6679/2048) ≤ (-4964259643/5000000000)) ∧ ((-1193526193/10000000000) ≤ Real.sin (6679/2048) ∧ Real.sin (6679/2048) ≤ (-74595387/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-840808199/1250000000) ≤ Real.cos (2035/512) ∧ Real.cos (2035/512) ≤ (-6726465591/10000000000)) ∧ ((-924954903/1250000000) ≤ Real.sin (2035/512) ∧ Real.sin (2035/512) ≤ (-7399639223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-147585811/2500000000) ≤ Real.cos (4765/1024) ∧ Real.cos (4765/1024) ≤ (-590343243/10000000000)) ∧ ((-1996511907/2000000000) ≤ Real.sin (4765/1024) ∧ Real.sin (4765/1024) ≤ (-4991279767/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((5546181407/10000000000) ≤ Real.cos (10855/2048) ∧ Real.cos (10855/2048) ≤ (173318169/312500000)) ∧ ((-4160524961/5000000000) ≤ Real.sin (10855/2048) ∧ Real.sin (10855/2048) ≤ (-8321049921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((9343947747/10000000000) ≤ Real.cos (6061/1024) ∧ Real.cos (6061/1024) ≤ (2335986937/2500000000)) ∧ ((-142495701/400000000) ≤ Real.sin (6061/1024) ∧ Real.sin (6061/1024) ≤ (-890598131/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((1948448969/2000000000) ≤ Real.cos (233/1024) ∧ Real.cos (233/1024) ≤ (4871122423/5000000000)) ∧ ((1127903517/5000000000) ≤ Real.sin (233/1024) ∧ Real.sin (233/1024) ≤ (451161407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((1399983823/2000000000) ≤ Real.cos (1629/2048) ∧ Real.cos (1629/2048) ≤ (1749979779/2500000000)) ∧ ((714150771/1000000000) ≤ Real.sin (1629/2048) ∧ Real.sin (1629/2048) ≤ (7141507711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((454957433/2000000000) ≤ Real.cos (2747/2048) ∧ Real.cos (2747/2048) ≤ (1137393583/5000000000)) ∧ ((389513221/400000000) ≤ Real.sin (2747/2048) ∧ Real.sin (2747/2048) ≤ (4868915263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-363920657/1250000000) ≤ Real.cos (1911/1024) ∧ Real.cos (1911/1024) ≤ (-582273051/2000000000)) ∧ ((4783407581/5000000000) ≤ Real.sin (1911/1024) ∧ Real.sin (1911/1024) ≤ (9566815163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp252 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 65 128 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 64 128 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt254 : ((-7182431029/10000000000) ≤ Real.cos (2429/1024) ∧ Real.cos (2429/1024) ≤ (-1795607757/2500000000)) ∧ ((6957922427/10000000000) ≤ Real.sin (2429/1024) ∧ Real.sin (2429/1024) ≤ (1739480607/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp255 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 65 128 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 64 128 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt257 : ((-4803558579/5000000000) ≤ Real.cos (2929/1024) ∧ Real.cos (2929/1024) ≤ (-9607117157/10000000000)) ∧ ((2775481927/10000000000) ≤ Real.sin (2929/1024) ∧ Real.sin (2929/1024) ≤ (346935241/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp258 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 65 128 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 64 128 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt260 : ((-9819213079/10000000000) ≤ Real.cos (853/256) ∧ Real.cos (853/256) ≤ (-4909606539/5000000000)) ∧ ((-473223951/2500000000) ≤ Real.sin (853/256) ∧ Real.sin (853/256) ≤ (-1892895803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp261 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (65/128) 65 128 (745691/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 64 128 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt263 : ((-1995502791/2500000000) ≤ Real.cos (3879/1024) ∧ Real.cos (3879/1024) ≤ (-7982011163/10000000000)) ∧ ((-3011955253/5000000000) ≤ Real.sin (3879/1024) ∧ Real.sin (3879/1024) ≤ (-1204782101/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp264 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (65/128) 65 128 (2933509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 64 128 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt266 : ((-4643466751/10000000000) ≤ Real.cos (4331/1024) ∧ Real.cos (4331/1024) ≤ (-18573867/40000000)) ∧ ((-1771307049/2000000000) ≤ Real.sin (4331/1024) ∧ Real.sin (4331/1024) ≤ (-2214133811/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp267 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (65/128) 65 128 (2886593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 64 128 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt269 : ((-109293803/2000000000) ≤ Real.cos (9539/2048) ∧ Real.cos (9539/2048) ≤ (-273234507/5000000000)) ∧ ((-9985057417/10000000000) ≤ Real.sin (9539/2048) ∧ Real.sin (9539/2048) ≤ (-1248132177/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp270 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (65/128) 65 128 (2841837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 64 128 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt272 : ((-9754200783/10000000000) ≤ Real.cos (6889/2048) ∧ Real.cos (6889/2048) ≤ (-4877100391/5000000000)) ∧ ((-2203535137/10000000000) ≤ Real.sin (6889/2048) ∧ Real.sin (6889/2048) ≤ (-68860473/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp273 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt275 : ((-9139189357/10000000000) ≤ Real.cos (2789/1024) ∧ Real.cos (2789/1024) ≤ (-2284797339/2500000000)) ∧ ((507370949/1250000000) ≤ Real.sin (2789/1024) ∧ Real.sin (2789/1024) ≤ (4058967593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp276 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt278 : ((2257240793/2500000000) ≤ Real.cos (455/1024) ∧ Real.cos (455/1024) ≤ (9028963173/10000000000)) ∧ ((859716791/2000000000) ≤ Real.sin (455/1024) ∧ Real.sin (455/1024) ≤ (1074645989/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp279 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt281 : ((-1835664113/2000000000) ≤ Real.cos (3635/1024) ∧ Real.cos (3635/1024) ≤ (-2294580141/2500000000)) ∧ ((-992422277/2500000000) ≤ Real.sin (3635/1024) ∧ Real.sin (3635/1024) ≤ (-3969689107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp282 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt284 : ((9808956567/10000000000) ≤ Real.cos (12467/2048) ∧ Real.cos (12467/2048) ≤ (1226119571/1250000000)) ∧ ((-972673/5000000) ≤ Real.sin (12467/2048) ∧ Real.sin (12467/2048) ≤ (-1945345999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp285 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt287 : ((-1849543297/5000000000) ≤ Real.cos (3993/2048) ∧ Real.cos (3993/2048) ≤ (-3699086593/10000000000)) ∧ ((1858136253/2000000000) ≤ Real.sin (3993/2048) ∧ Real.sin (3993/2048) ≤ (4645340633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp288 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt290 : ((-7859823887/10000000000) ≤ Real.cos (7799/2048) ∧ Real.cos (7799/2048) ≤ (-3929911943/5000000000)) ∧ ((-6182488859/10000000000) ≤ Real.sin (7799/2048) ∧ Real.sin (7799/2048) ≤ (-3091244429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp291 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt293 : ((6704956417/10000000000) ≤ Real.cos (2789/512) ∧ Real.cos (2789/512) ≤ (3352478209/5000000000)) ∧ ((-7419134683/10000000000) ≤ Real.sin (2789/512) ∧ Real.sin (2789/512) ≤ (-3709567341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp294 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt296 : ((8078088247/10000000000) ≤ Real.cos (1291/2048) ∧ Real.cos (1291/2048) ≤ (1009761031/1250000000)) ∧ ((5894445713/10000000000) ≤ Real.sin (1291/2048) ∧ Real.sin (1291/2048) ≤ (2947222857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp297 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt299 : ((-3013627/8000000) ≤ Real.cos (501/256) ∧ Real.cos (501/256) ≤ (-3767033749/10000000000)) ∧ ((9263339393/10000000000) ≤ Real.sin (501/256) ∧ Real.sin (501/256) ≤ (4631669697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp300 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt302 : ((-999652171/1000000000) ≤ Real.cos (811/256) ∧ Real.cos (811/256) ≤ (-9996521709/10000000000)) ∧ ((-263730383/10000000000) ≤ Real.sin (811/256) ∧ Real.sin (811/256) ≤ (-131865191/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp303 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt305 : ((-4170184293/10000000000) ≤ Real.cos (4385/1024) ∧ Real.cos (4385/1024) ≤ (-1042546073/2500000000)) ∧ ((-1817796061/2000000000) ≤ Real.sin (4385/1024) ∧ Real.sin (4385/1024) ≤ (-568061269/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp306 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt308 : ((1131079519/2000000000) ≤ Real.cos (5441/1024) ∧ Real.cos (5441/1024) ≤ (1413849399/2500000000)) ∧ ((-8247210319/10000000000) ≤ Real.sin (5441/1024) ∧ Real.sin (5441/1024) ≤ (-4123605159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp309 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt311 : ((1999904981/2000000000) ≤ Real.cos (803/128) ∧ Real.cos (803/128) ≤ (4999762453/5000000000)) ∧ ((-97476529/10000000000) ≤ Real.sin (803/128) ∧ Real.sin (803/128) ≤ (-6092283/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp312 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt314 : ((1260887039/2000000000) ≤ Real.cos (455/512) ∧ Real.cos (455/512) ≤ (1576108799/2500000000)) ∧ ((1552470249/2000000000) ≤ Real.sin (455/512) ∧ Real.sin (455/512) ≤ (3881175623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp315 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt317 : ((-160922781/1000000000) ≤ Real.cos (887/512) ∧ Real.cos (887/512) ≤ (-1609227809/10000000000)) ∧ ((9869669997/10000000000) ≤ Real.sin (887/512) ∧ Real.sin (887/512) ≤ (4934834999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp318 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt320 : ((-817487889/1000000000) ≤ Real.cos (5177/2048) ∧ Real.cos (5177/2048) ≤ (-8174878889/10000000000)) ∧ ((2879728943/5000000000) ≤ Real.sin (5177/2048) ∧ Real.sin (5177/2048) ≤ (5759457887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp321 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt323 : ((-9903992221/10000000000) ≤ Real.cos (3359/1024) ∧ Real.cos (3359/1024) ≤ (-495199611/500000000)) ∧ ((-10799741/78125000) ≤ Real.sin (3359/1024) ∧ Real.sin (3359/1024) ≤ (-1382366847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp324 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt326 : ((-6580667647/10000000000) ≤ Real.cos (2045/512) ∧ Real.cos (2045/512) ≤ (-3290333823/5000000000)) ∧ ((-1882398957/2500000000) ≤ Real.sin (2045/512) ∧ Real.sin (2045/512) ≤ (-7529595827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp327 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt329 : ((-78078427/2000000000) ≤ Real.cos (9571/2048) ∧ Real.cos (9571/2048) ≤ (-195196067/5000000000)) ∧ ((-4996188397/5000000000) ≤ Real.sin (9571/2048) ∧ Real.sin (9571/2048) ≤ (-9992376793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp330 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt332 : ((2857824869/5000000000) ≤ Real.cos (10897/2048) ∧ Real.cos (10897/2048) ≤ (5715649739/10000000000)) ∧ ((-4102784057/5000000000) ≤ Real.sin (10897/2048) ∧ Real.sin (10897/2048) ≤ (-8205568113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp333 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt335 : ((9415034679/10000000000) ≤ Real.cos (3041/512) ∧ Real.cos (3041/512) ≤ (235375867/250000000)) ∧ ((-421254117/1250000000) ≤ Real.sin (3041/512) ∧ Real.sin (3041/512) ≤ (-674006587/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp336 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 66 128 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 65 128 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 66 128 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 65 128 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 66 128 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 65 128 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (33/64) 66 128 (2955769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 65 128 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (9852740598056104503/1024000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (437601/131072) (438815/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6847/2048) (607/131072) (by norm_num) hx2
  have hc2r : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957590989/2000000000) := cos_encl2 _ (6847/2048) (isub (-2451653103/2500000000) (-1957590989/2000000000) (imul_py (-9797336209/10000000000) (-2449307787/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-9276203/10000000000) (9276203/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957655121/10000000000) := sin_encl2 _ (6847/2048) (iadd (-512105091/2500000000) (-1957655121/10000000000) (imul_py (-2003048483/10000000000) (-1001513501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45371881/10000000000) (45371881/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957590989/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957655121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1285609117/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6381163897/10000000000) := imul_px (-1285609117/2000000000) (-6381163897/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-671350051/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1276274589/10000000000) := imul_px (-671350051/5000000000) (-1276274589/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (714390883/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3618836103/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-671350051/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1276274589/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (15616224377259601681/1024000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406927/524288) (1414705/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5511/2048) (3889/524288) (by norm_num) hx3
  have hc3r : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4484488641/5000000000) := cos_encl2 _ (5511/2048) (isub (-9033843731/10000000000) (-4484488641/5000000000) (imul_py (-1125191791/1250000000) (-1800257337/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32309403/10000000000) (32309403/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2211250011/5000000000) := sin_encl2 _ (5511/2048) (iadd (536104901/1250000000) (2211250011/5000000000) (imul_nn (4355609699/10000000000) (4355729531/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-66770491/10000000000) (66770491/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4484488641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2211250011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4625161827/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4552705343/10000000000) := imul_px (-4625161827/10000000000) (-4552705343/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1088519937/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1132119333/5000000000) := imul_nn (1088519937/5000000000) (1132119333/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-263301853/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-23346731/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (208584943/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (987964077/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (19705481196125428491/1024000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (206609/524288) (216303/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (413/1024) (4847/524288) (by norm_num) hx4
  have hc4r : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9233913227/10000000000) := cos_encl2 _ (413/1024) (isub (2290238073/2500000000) (9233913227/10000000000) (imul_nn (1149654529/1250000000) (9197629287/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1814197/500000000) (1814197/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004887671/5000000000) := sin_encl2 _ (413/1024) (iadd (767908989/2000000000) (2004887671/5000000000) (imul_nn (1962288141/5000000000) (784948801/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85031337/10000000000) (85031337/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9233913227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2004887671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1946823363/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (198369829/500000000) := imul_nn (1946823363/5000000000) (198369829/500000000) hp4 hc4 (by norm_num)
  have hi4 : (163190803/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (215352481/1250000000) := imul_nn (163190803/1000000000) (215352481/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1420219657/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (151676367/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1233123901/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (108431357/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (45754710412562504643/2048000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3683935/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7173/2048) (11359/1048576) (by norm_num) hx5
  have hc5r : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658589409/5000000000) := cos_encl2 _ (7173/2048) (isub (-4697111041/5000000000) (-4658589409/5000000000) (imul_py (-935597493/1000000000) (-935542597/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2390447/625000000) (2390447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342912607/1000000000) := sin_encl2 _ (7173/2048) (iadd (-3632035793/10000000000) (-342912607/1000000000) (imul_py (-3530684513/10000000000) (-70609547/200000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1266891/125000000) (1266891/125000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4658589409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-342912607/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3523109331/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-690110557/2000000000) := imul_px (-3523109331/10000000000) (-690110557/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1362120151/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1269953141/10000000000) := imul_px (-1362120151/10000000000) (-1269953141/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-682670017/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-83405089/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1104127651/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (22512981/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (50937929950657822909/2048000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3157395/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6179/1024) (6253/524288) (by norm_num) hx6
  have hc6r : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860485823/5000000000) := cos_encl2 _ (6179/1024) (isub (9661498189/10000000000) (4860485823/5000000000) (imul_nn (302840321/312500000) (9691579563/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-29392083/10000000000) (29392083/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348640333/10000000000) := sin_encl2 _ (6179/1024) (iadd (-515998357/2000000000) (-2348640333/10000000000) (imul_py (-2464403697/10000000000) (-2464228421/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14448511/1250000000) (14448511/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860485823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2348640333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (127890721/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3262300323/10000000000) := imul_nn (127890721/400000000) (3262300323/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-865829913/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-194308183/2500000000) := imul_px (-865829913/10000000000) (-194308183/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (314324751/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1422637439/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (119148869/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (165899513/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (55320279627466940591/2048000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (998805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3875/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37931529/125000000) := cos_encl2 _ (3875/2048) (isub (-3281094659/10000000000) (-37931529/125000000) (imul_py (-3157941493/10000000000) (-1578837743/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61576583/5000000000) (61576583/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905853159/2000000000) := sin_encl2 _ (3875/2048) (iadd (2361622377/2500000000) (1905853159/2000000000) (imul_nn (4743739017/5000000000) (9488277269/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-20494263/5000000000) (20494263/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-37931529/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905853159/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1002391533/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-114134291/1250000000) := imul_px (-1002391533/10000000000) (-114134291/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2842406861/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2911240407/10000000000) := imul_nn (2842406861/10000000000) (2911240407/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (60488259/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (38644011/200000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3080704599/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3574838459/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (59116443588389476529/2048000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1971563/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7673/2048) (7275/524288) (by norm_num) hx8
  have hc8r : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4072684779/5000000000) := cos_encl2 _ (7673/2048) (isub (-4152000693/5000000000) (-4072684779/5000000000) (imul_py (-514067587/625000000) (-514018097/625000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39459997/5000000000) (39459997/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114570987/2000000000) := sin_encl2 _ (7673/2048) (iadd (-2900832153/5000000000) (-1114570987/2000000000) (imul_py (-2843766697/5000000000) (-5686985847/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3566591/312500000) (3566591/312500000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4072684779/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1114570987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2338660691/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1128508289/5000000000) := imul_px (-2338660691/10000000000) (-1128508289/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1633926059/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-12064011/78125000) := imul_px (-1633926059/10000000000) (-12064011/78125000) hp8 hs8 (by norm_num)
  have hS8 : (-103306777/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-81204007/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (72338927/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2030645051/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (15616224377266197209/512000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5659117/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11023/2048) (15341/1048576) (by norm_num) hx9
  have hc9r : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3162016863/5000000000) := cos_encl2 _ (11023/2048) (isub (1523501553/2500000000) (3162016863/5000000000) (imul_nn (388042981/625000000) (3104676121/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-28670371/2500000000) (28670371/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7746935093/10000000000) := sin_encl2 _ (11023/2048) (iadd (-19823659/25000000) (-7746935093/10000000000) (imul_py (-1959654701/2500000000) (-7837779889/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22711199/2500000000) (22711199/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3162016863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7746935093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (392550997/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (207211071/1250000000) := imul_nn (392550997/2500000000) (207211071/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1039256093/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-399220741/2000000000) := imul_px (-1039256093/5000000000) (-399220741/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (185937443/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (66643627/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-315866823/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (17270673/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (6546019160870112419/204800000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (286577/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1151/2048) (8079/524288) (by norm_num) hx10
  have hc10r : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (133499429/156250000) := cos_encl2 _ (1151/2048) (isub (261835247/312500000) (133499429/156250000) (imul_nn (8460843359/10000000000) (8461848001/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16423091/2000000000) (16423091/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (27296441/50000000) := sin_encl2 _ (1151/2048) (iadd (5197870341/10000000000) (27296441/50000000) (imul_nn (5328262931/10000000000) (532889561/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-13039259/1000000000) (13039259/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (133499429/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (27296441/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2022974033/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (210031619/1000000000) := imul_nn (2022974033/10000000000) (210031619/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (15687281/125000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (335506801/2500000000) := imul_nn (15687281/125000000) (335506801/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (553344761/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (343318873/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (311624417/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (27531371/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (34084882355179125593/1024000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960599/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1931/1024) (16745/1048576) (by norm_num) hx11
  have hc11r : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1472708497/5000000000) := cos_encl2 _ (1931/1024) (isub (-649897587/2000000000) (-1472708497/5000000000) (imul_py (-1548824977/5000000000) (-123890199/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-151837981/10000000000) (151837981/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9557598737/10000000000) := sin_encl2 _ (1931/1024) (iadd (4728725953/5000000000) (9557598737/10000000000) (imul_nn (1901383827/2000000000) (2377032877/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-49467229/10000000000) (49467229/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1472708497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9557598737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-188432817/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-670520277/10000000000) := imul_px (-188432817/2500000000) (-670520277/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2152976399/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2216921913/10000000000) := imul_nn (2152976399/10000000000) (2216921913/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2012992537/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2762668453/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2776225233/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3593490463/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (70643411146796414027/2048000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227289/1048576) (3261799/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6337/2048) (17255/1048576) (by norm_num) hx12
  have hc12r : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9979647929/10000000000) := cos_encl2 _ (6337/2048) (isub (-9996579471/10000000000) (-9979647929/10000000000) (imul_py (-9988789913/10000000000) (-9987437487/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3894779/5000000000) (3894779/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (637738797/10000000000) := sin_encl2 _ (6337/2048) (iadd (154465317/5000000000) (637738797/10000000000) (imul_nn (473302669/10000000000) (236683381/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-32874407/2000000000) (32874407/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9979647929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (637738797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2199002283/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2153067787/10000000000) := imul_px (-2199002283/10000000000) (-2153067787/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (66650507/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (140286893/10000000000) := imul_nn (66650507/10000000000) (140286893/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-93004873/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (304800333/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (142143787/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (933444339/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (72918945283247368971/2048000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4392509/1048576) (4428227/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4307/1024) (17859/1048576) (by norm_num) hx13
  have hc13r : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2350048667/5000000000) := cos_encl2 _ (4307/1024) (isub (-4998694231/10000000000) (-2350048667/5000000000) (imul_py (-1212436871/2500000000) (-4849044081/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-148946747/10000000000) (148946747/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2165353461/2500000000) := sin_encl2 _ (4307/1024) (iadd (-1765576169/2000000000) (-2165353461/2500000000) (imul_py (-2186320387/2500000000) (-8744013141/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-82599297/10000000000) (82599297/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2350048667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2165353461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1047243499/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-965149493/10000000000) := imul_px (-1047243499/10000000000) (-965149493/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-46236779/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-88929639/500000000) := imul_px (-46236779/250000000) (-88929639/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-246650649/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-355548827/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (49670229/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (30549759/156250000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (937822010295068791/25600000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5508129/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5361/1024) (18465/1048576) (by norm_num) hx14
  have hc14r : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2573524477/5000000000) := cos_encl2 _ (5361/1024) (isub (2420577719/5000000000) (2573524477/5000000000) (imul_nn (998743/2000000) (312155587/625000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-76279781/5000000000) (76279781/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8574139053/10000000000) := sin_encl2 _ (5361/1024) (iadd (-1750276839/2000000000) (-8574139053/10000000000) (imul_py (-8663433253/10000000000) (-1732417999/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-43975471/5000000000) (43975471/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2573524477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8574139053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (237417571/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (515355409/5000000000) := imul_nn (237417571/2500000000) (515355409/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1752488939/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1681954891/10000000000) := imul_px (-1752488939/10000000000) (-1681954891/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-283582961/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (675161991/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-759084359/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (54645937/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (76987159167108033259/2048000000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6512981/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3171/512) (18773/1048576) (by norm_num) hx15
  have hc15r : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975743843/10000000000) := cos_encl2 _ (3171/512) (isub (9942027229/10000000000) (9975743843/10000000000) (imul_nn (9958087443/10000000000) (9959683629/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-8030107/5000000000) (8030107/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-179649149/2500000000) := sin_encl2 _ (3171/512) (iadd (-1075363329/10000000000) (-179649149/2500000000) (imul_py (-448525923/5000000000) (-896908079/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-178311483/10000000000) (178311483/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9975743843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-179649149/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (186898461/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1915424593/10000000000) := imul_nn (186898461/1000000000) (1915424593/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-8259143/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-67543869/5000000000) := imul_px (-8259143/400000000) (-67543869/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1585401649/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (323823323/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-482781467/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (138141947/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (39410962392264019609/1024000000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (865211/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (413/512) (19387/1048576) (by norm_num) hx16
  have hc16r : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3526380253/5000000000) := cos_encl2 _ (413/512) (isub (3392305327/5000000000) (3526380253/5000000000) (imul_nn (345904713/500000000) (69192769/100000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-66741803/5000000000) (66741803/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1836899447/2500000000) := sin_encl2 _ (413/512) (iadd (7090504389/10000000000) (1836899447/2500000000) (imul_nn (7218434097/10000000000) (90245851/125000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-31982427/2500000000) (31982427/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3526380253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1836899447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1225622497/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1017159/7812500) := imul_nn (1225622497/10000000000) (1017159/7812500) hp16 hc16 (by norm_num)
  have hi16 : (256176283/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1356391483/10000000000) := imul_nn (256176283/2000000000) (1356391483/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1405512073/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (486568763/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (315318481/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (149453343/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (20136355539536860351/512000000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1748157/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (211/128) (19645/1048576) (by norm_num) hx17
  have hc17r : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58871087/1000000000) := cos_encl2 _ (211/128) (isub (-15037763/156250000) (-58871087/1000000000) (imul_py (-775631913/10000000000) (-775495789/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-186784919/10000000000) (186784919/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (312012681/312500000) := sin_encl2 _ (211/128) (iadd (1990718653/2000000000) (312012681/312500000) (imul_nn (9968124677/10000000000) (498493719/500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3632853/2500000000) (3632853/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-58871087/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (312012681/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-171221657/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-10244339/1000000000) := imul_px (-171221657/10000000000) (-10244339/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (1732055403/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1776305699/10000000000) := imul_nn (1732055403/10000000000) (1776305699/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2639802489/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1895053357/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (511843471/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3270839129/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-370127609/2500000000) (-101054939/1000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (14210154333/5000000000) (11361694123/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (-2910768169/10000000000) (-174153763/1000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (24029030061/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (667104523/156250000) := iadd (24029030061/10000000000) (667104523/156250000) (iadd (2693979823/1000000000) (22218113551/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36644016093/10000000000) (52661756179/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-255534307/2000000000) (-391880157/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (29444941851/10000000000) (30197196883/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1807644881/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (24494485863/10000000000) := isub (1807644881/2500000000) (24494485863/10000000000) (isub (37427776407/10000000000) (26969713857/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (3921661/1000000000) (3344173/500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (3005407901/1250000000) (4936187009/2000000000) hT hi17 (by norm_num)
  have hY := iadd (12041239909/5000000000) (4949563701/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-297380583/1250000000) (-1422052311/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-346934707/5000000000) (-331526229/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-857996103/5000000000) (-728182897/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-386598175049/2000000000) (-1929250891207/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15182723999/5000000000) (16282653809/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (3952780029/2000000000) (33096990063/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2629731913/5000000000) (723074269/1250000000) hwi hi17 (by norm_num)
  have hZ := iadd (25023363971/10000000000) (7776316843/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-278794297/5000000000) (-311073943/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-171679135391/5000000000) (-66831388597/2000000000) hw hi17 (by norm_num)
  have hZI := isub (333599354391/10000000000) (343047196839/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2944446089/2500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (6168809113/2000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2307490481/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (27034085873/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2944446089/2500000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2307490481/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (39/64) (79/128) (3557/256) (2984801/16777216) (2944446089/2500000000) (2307490481/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (9852740598056104503/1024000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (437601/131072) (438815/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6847/2048) (607/131072) (by norm_num) hx2
  have hc2r : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957590989/2000000000) := cos_encl2 _ (6847/2048) (isub (-2451653103/2500000000) (-1957590989/2000000000) (imul_py (-9797336209/10000000000) (-2449307787/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-9276203/10000000000) (9276203/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957655121/10000000000) := sin_encl2 _ (6847/2048) (iadd (-512105091/2500000000) (-1957655121/10000000000) (imul_py (-2003048483/10000000000) (-1001513501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45371881/10000000000) (45371881/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957590989/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957655121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6393330379/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1586675503/2500000000) := imul_px (-6393330379/10000000000) (-1586675503/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-41732773/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-634690993/5000000000) := imul_px (-41732773/312500000) (-634690993/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3606669621/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (913324497/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-41732773/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-634690993/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (15616224377259601681/1024000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406927/524288) (1414705/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5511/2048) (3889/524288) (by norm_num) hx3
  have hc3r : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4484488641/5000000000) := cos_encl2 _ (5511/2048) (isub (-9033843731/10000000000) (-4484488641/5000000000) (imul_py (-1125191791/1250000000) (-1800257337/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32309403/10000000000) (32309403/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2211250011/5000000000) := sin_encl2 _ (5511/2048) (iadd (536104901/1250000000) (2211250011/5000000000) (imul_nn (4355609699/10000000000) (4355729531/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-66770491/10000000000) (66770491/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4484488641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2211250011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-36685077/80000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-564224577/1250000000) := imul_px (-36685077/80000000) (-564224577/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2158434267/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (561222051/2500000000) := imul_nn (2158434267/10000000000) (561222051/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-244741251/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-215124657/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (822985531/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (487753109/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (19705481196125428491/1024000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (206609/524288) (216303/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (413/1024) (4847/524288) (by norm_num) hx4
  have hc4r : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9233913227/10000000000) := cos_encl2 _ (413/1024) (isub (2290238073/2500000000) (9233913227/10000000000) (imul_nn (1149654529/1250000000) (9197629287/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1814197/500000000) (1814197/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004887671/5000000000) := sin_encl2 _ (413/1024) (iadd (767908989/2000000000) (2004887671/5000000000) (imul_nn (1962288141/5000000000) (784948801/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85031337/10000000000) (85031337/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9233913227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2004887671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1925852331/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (981164951/2500000000) := imul_nn (1925852331/5000000000) (981164951/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1614329241/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1704261641/10000000000) := imul_nn (1614329241/10000000000) (1704261641/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1436369829/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (383020147/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (609328693/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2679767859/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (45754710412562504643/2048000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3683935/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7173/2048) (11359/1048576) (by norm_num) hx5
  have hc5r : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658589409/5000000000) := cos_encl2 _ (7173/2048) (isub (-4697111041/5000000000) (-4658589409/5000000000) (imul_py (-935597493/1000000000) (-935542597/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2390447/625000000) (2390447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342912607/1000000000) := sin_encl2 _ (7173/2048) (iadd (-3632035793/10000000000) (-342912607/1000000000) (imul_py (-3530684513/10000000000) (-70609547/200000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1266891/125000000) (1266891/125000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4658589409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-342912607/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1739544013/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-340743841/1000000000) := imul_px (-1739544013/5000000000) (-340743841/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-672550219/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1254085181/10000000000) := imul_px (-672550219/5000000000) (-1254085181/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-37896773/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-171638617/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (546107167/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (712841339/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (50937929950657822909/2048000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3157395/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6179/1024) (6253/524288) (by norm_num) hx6
  have hc6r : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860485823/5000000000) := cos_encl2 _ (6179/1024) (isub (9661498189/10000000000) (4860485823/5000000000) (imul_nn (302840321/312500000) (9691579563/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-29392083/10000000000) (29392083/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348640333/10000000000) := sin_encl2 _ (6179/1024) (iadd (-515998357/2000000000) (-2348640333/10000000000) (imul_py (-2464403697/10000000000) (-2464228421/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14448511/1250000000) (14448511/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860485823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2348640333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1576412047/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3216952403/10000000000) := imul_nn (1576412047/5000000000) (3216952403/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-853794361/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-383214367/5000000000) := imul_px (-853794361/10000000000) (-383214367/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1273237863/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2873675169/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (238419973/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (82406743/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (55320279627466940591/2048000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (998805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3875/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37931529/125000000) := cos_encl2 _ (3875/2048) (isub (-3281094659/10000000000) (-37931529/125000000) (imul_py (-3157941493/10000000000) (-1578837743/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61576583/5000000000) (61576583/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905853159/2000000000) := sin_encl2 _ (3875/2048) (iadd (2361622377/2500000000) (1905853159/2000000000) (imul_nn (4743739017/5000000000) (9488277269/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-20494263/5000000000) (20494263/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-37931529/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905853159/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-123408479/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-899298421/10000000000) := imul_px (-123408479/1250000000) (-899298421/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1399761183/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (35841459/125000000) := imul_nn (1399761183/5000000000) (35841459/125000000) hp7 hs7 (by norm_num)
  have hS7 : (779603947/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (493594187/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3037942339/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (440821333/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (59116443588389476529/2048000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1971563/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7673/2048) (7275/524288) (by norm_num) hx8
  have hc8r : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4072684779/5000000000) := cos_encl2 _ (7673/2048) (isub (-4152000693/5000000000) (-4072684779/5000000000) (imul_py (-514067587/625000000) (-514018097/625000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39459997/5000000000) (39459997/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114570987/2000000000) := sin_encl2 _ (7673/2048) (iadd (-2900832153/5000000000) (-1114570987/2000000000) (imul_py (-2843766697/5000000000) (-5686985847/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3566591/312500000) (3566591/312500000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4072684779/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1114570987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2300974661/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-555161423/2500000000) := imul_px (-2300974661/10000000000) (-555161423/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1607596379/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1519309371/10000000000) := imul_px (-1607596379/10000000000) (-1519309371/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-741766767/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-15391809/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (35758649/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2007261293/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (15616224377266197209/512000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5659117/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11023/2048) (15341/1048576) (by norm_num) hx9
  have hc9r : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3162016863/5000000000) := cos_encl2 _ (11023/2048) (isub (1523501553/2500000000) (3162016863/5000000000) (imul_nn (388042981/625000000) (3104676121/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-28670371/2500000000) (28670371/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7746935093/10000000000) := sin_encl2 _ (11023/2048) (iadd (-19823659/25000000) (-7746935093/10000000000) (imul_py (-1959654701/2500000000) (-7837779889/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22711199/2500000000) (22711199/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3162016863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7746935093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1543480351/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1629475607/10000000000) := imul_nn (1543480351/10000000000) (1629475607/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1021568517/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-196213159/1000000000) := imul_px (-1021568517/5000000000) (-196213159/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (50107099/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1383206663/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-306395537/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (45129703/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (6546019160870112419/204800000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (286577/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1151/2048) (8079/524288) (by norm_num) hx10
  have hc10r : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (133499429/156250000) := cos_encl2 _ (1151/2048) (isub (261835247/312500000) (133499429/156250000) (imul_nn (8460843359/10000000000) (8461848001/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16423091/2000000000) (16423091/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (27296441/50000000) := sin_encl2 _ (1151/2048) (iadd (5197870341/10000000000) (27296441/50000000) (imul_nn (5328262931/10000000000) (532889561/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-13039259/1000000000) (13039259/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (133499429/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (27296441/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1986908061/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2062871327/10000000000) := imul_nn (1986908061/10000000000) (2062871327/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (123260841/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (164762659/1250000000) := imul_nn (123260841/1000000000) (164762659/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (557724329/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (344607799/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (77477167/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (54529239/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (34084882355179125593/1024000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960599/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1931/1024) (16745/1048576) (by norm_num) hx11
  have hc11r : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1472708497/5000000000) := cos_encl2 _ (1931/1024) (isub (-649897587/2000000000) (-1472708497/5000000000) (imul_py (-1548824977/5000000000) (-123890199/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-151837981/10000000000) (151837981/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9557598737/10000000000) := sin_encl2 _ (1931/1024) (iadd (4728725953/5000000000) (9557598737/10000000000) (imul_nn (1901383827/2000000000) (2377032877/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-49467229/10000000000) (49467229/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1472708497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9557598737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-739742593/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-32903801/500000000) := imul_px (-739742593/10000000000) (-32903801/500000000) hp11 hc11 (by norm_num)
  have hi11 : (52825477/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1087888771/5000000000) := imul_nn (52825477/250000000) (1087888771/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (512219763/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (278800197/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (42700569/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3539008517/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (70643411146796414027/2048000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227289/1048576) (3261799/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6337/2048) (17255/1048576) (by norm_num) hx12
  have hc12r : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9979647929/10000000000) := cos_encl2 _ (6337/2048) (isub (-9996579471/10000000000) (-9979647929/10000000000) (imul_py (-9988789913/10000000000) (-9987437487/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3894779/5000000000) (3894779/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (637738797/10000000000) := sin_encl2 _ (6337/2048) (iadd (154465317/5000000000) (637738797/10000000000) (imul_nn (473302669/10000000000) (236683381/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-32874407/2000000000) (32874407/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9979647929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (637738797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1078361839/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1055836369/5000000000) := imul_px (-1078361839/5000000000) (-1055836369/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (65369079/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1375897/100000000) := imul_nn (65369079/10000000000) (1375897/100000000) hp12 hs12 (by norm_num)
  have hS12 : (-53922313/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (42270577/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (559641099/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3676598217/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (72918945283247368971/2048000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4392509/1048576) (4428227/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4307/1024) (17859/1048576) (by norm_num) hx13
  have hc13r : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2350048667/5000000000) := cos_encl2 _ (4307/1024) (isub (-4998694231/10000000000) (-2350048667/5000000000) (imul_py (-1212436871/2500000000) (-4849044081/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-148946747/10000000000) (148946747/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2165353461/2500000000) := sin_encl2 _ (4307/1024) (iadd (-1765576169/2000000000) (-2165353461/2500000000) (imul_py (-2186320387/2500000000) (-8744013141/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-82599297/10000000000) (82599297/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2350048667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2165353461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1026466873/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-946001683/10000000000) := imul_px (-1026466873/10000000000) (-946001683/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-906389431/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-435826723/2500000000) := imul_px (-906389431/5000000000) (-435826723/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1134311499/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-269672451/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (985426633/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (77331653/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (937822010295068791/25600000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5508129/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5361/1024) (18465/1048576) (by norm_num) hx14
  have hc14r : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2573524477/5000000000) := cos_encl2 _ (5361/1024) (isub (2420577719/5000000000) (2573524477/5000000000) (imul_nn (998743/2000000) (312155587/625000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-76279781/5000000000) (76279781/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8574139053/10000000000) := sin_encl2 _ (5361/1024) (iadd (-1750276839/2000000000) (-8574139053/10000000000) (imul_py (-8663433253/10000000000) (-1732417999/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-43975471/5000000000) (43975471/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2573524477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8574139053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (465145309/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (504838869/5000000000) := imul_nn (465145309/5000000000) (504838869/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-858363489/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-164763169/1000000000) := imul_px (-858363489/5000000000) (-164763169/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-204020881/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (740005287/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-146260069/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (57131927/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp74 rp75 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (76987159167108033259/2048000000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6512981/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3171/512) (18773/1048576) (by norm_num) hx15
  have hc15r : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975743843/10000000000) := cos_encl2 _ (3171/512) (isub (9942027229/10000000000) (9975743843/10000000000) (imul_nn (9958087443/10000000000) (9959683629/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-8030107/5000000000) (8030107/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-179649149/2500000000) := sin_encl2 _ (3171/512) (iadd (-1075363329/10000000000) (-179649149/2500000000) (imul_py (-448525923/5000000000) (-896908079/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-178311483/10000000000) (178311483/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9975743843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-179649149/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (182985879/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1875325913/10000000000) := imul_nn (182985879/1000000000) (1875325913/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-8086241/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-2066559/156250000) := imul_px (-8086241/400000000) (-2066559/156250000) hp15 hs15 (by norm_num)
  have hS15 : (1625837909/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (817291/3125000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-93345637/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (153399859/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp76 rp77 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (39410962392264019609/1024000000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (865211/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (413/512) (19387/1048576) (by norm_num) hx16
  have hc16r : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3526380253/5000000000) := cos_encl2 _ (413/512) (isub (3392305327/5000000000) (3526380253/5000000000) (imul_nn (345904713/500000000) (69192769/100000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-66741803/5000000000) (66741803/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1836899447/2500000000) := sin_encl2 _ (413/512) (iadd (7090504389/10000000000) (1836899447/2500000000) (imul_nn (7218434097/10000000000) (90245851/125000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-31982427/2500000000) (31982427/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3526380253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1836899447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1199359917/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (637032591/5000000000) := imul_nn (1199359917/10000000000) (637032591/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (5013739/40000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (331831717/2500000000) := imul_nn (5013739/40000000) (331831717/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1412598913/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1944698191/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15998919/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1480726727/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp78 rp79 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (20136355539536860351/512000000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1748157/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (211/128) (19645/1048576) (by norm_num) hx17
  have hc17r : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58871087/1000000000) := cos_encl2 _ (211/128) (isub (-15037763/156250000) (-58871087/1000000000) (imul_py (-775631913/10000000000) (-775495789/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-186784919/10000000000) (186784919/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (312012681/312500000) := sin_encl2 _ (211/128) (iadd (1990718653/2000000000) (312012681/312500000) (imul_nn (9968124677/10000000000) (498493719/500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3632853/2500000000) (3632853/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-58871087/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (312012681/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-167473403/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-20040159/2000000000) := imul_px (-167473403/10000000000) (-20040159/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1694138853/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (868710081/5000000000) := imul_nn (1694138853/10000000000) (868710081/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2657724423/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3789195587/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2014117233/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3218146889/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-362637859/2500000000) (-498323329/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (27958661531/10000000000) (44714642517/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-2847047851/10000000000) (-340682703/2000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (5915265561/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (5251822793/1250000000) := iadd (5915265561/2500000000) (5251822793/1250000000) (iadd (5301622019/2000000000) (43717995859/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3689279669/1000000000) (3290568531/625000000) hT hS17 (by norm_num)
  have f2 := imul_py (-153993357/1250000000) (-377646981/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (28800360501/10000000000) (14768071377/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4055973949/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (25080682851/10000000000) := isub (4055973949/5000000000) (25080682851/10000000000) (isub (9412022663/2500000000) (6735130419/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (18787649/5000000000) (64110913/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (5879232599/2500000000) (1508789921/625000000) hT hi17 (by norm_num)
  have hY := iadd (11777252847/5000000000) (24204749649/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-145435277/625000000) (-139092207/1000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-166276539/2500000000) (-635302069/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-1691662363/10000000000) (-362907957/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-966486282349/5000000000) (-1929232580661/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (32534408569/10000000000) (3557/1024) hT h2s (by norm_num)
  have g1 := imul_nx (2416382979/1250000000) (8093037333/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (5511780561/10000000000) (1508789921/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (24842844393/10000000000) (4800913627/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-145435277/2500000000) (-4074967/125000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-6716771013/200000000) (-326838787137/10000000000) hw hi17 (by norm_num)
  have hZI := isub (326257046029/10000000000) (33551255329/1000000000) g3 g4 (by norm_num)
  have hPR2 : (11680466067/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (1521280031/500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (100741551/100000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (6892795853/2500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11680466067/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (100741551/100000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (79/128) (5/8) (3557/256) (729865/4194304) (11680466067/10000000000) (100741551/100000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (56939/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (56939/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19733553656976663563/2048000000000000000) := imul_nn (1232762260624206399/128000000000000000) (19733553656976663563/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1757637/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6861/2048) (1221/524288) (by norm_num) hx2
  have hc2r : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889283723/5000000000) := cos_encl2 _ (6861/2048) (isub (-2447058849/2500000000) (-4889283723/5000000000) (imul_py (-9783414687/10000000000) (-1956677631/2000000000) pt80.1 hd2.1 (by norm_num)) (imul_nx (-4820709/10000000000) (4820709/10000000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511796299/2500000000) := sin_encl2 _ (6861/2048) (iadd (-2092759467/10000000000) (-511796299/2500000000) (imul_py (-2069975139/10000000000) (-517492381/2500000000) pt80.2 hd2.1 (by norm_num)) (imul_nx (-2848041/1250000000) (2848041/1250000000) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4889283723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-511796299/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6921329257/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-859643447/1250000000) := imul_px (-6921329257/10000000000) (-859643447/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-36995119/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-719880227/5000000000) := imul_px (-36995119/250000000) (-719880227/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3078670743/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (390356553/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-36995119/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-719880227/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62553885104524134061/4096000000000000000) := imul_nn (1953881955394576073/128000000000000000) (62553885104524134061/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (709353/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2767/1024) (1001/262144) (by norm_num) hx3
  have hc3r : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2258392803/2500000000) := cos_encl2 _ (2767/1024) (isub (-2266531971/2500000000) (-2258392803/2500000000) (imul_py (-4524941269/5000000000) (-4524908279/5000000000) pt83.1 hd3.1 (by norm_num)) (imul_px (-8122673/5000000000) (8122673/5000000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2144461307/5000000000) := sin_encl2 _ (2767/1024) (iadd (2109888713/5000000000) (2144461307/5000000000) (imul_nn (4254334511/10000000000) (4254365529/10000000000) pt83.2 hd3.1 (by norm_num)) (imul_nx (-6911417/2000000000) (6911417/2000000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2258392803/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2144461307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2617166451/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2585480383/5000000000) := imul_px (-2617166451/5000000000) (-2585480383/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1207734073/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2476211349/10000000000) := imul_nn (1207734073/5000000000) (2476211349/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2155662159/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1024054171/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (467831693/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (207290179/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3946710731392804621/204800000000000000) := imul_nn (2465524521250066803/128000000000000000) (3946710731392804621/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (221057/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (427/1024) (2433/524288) (by norm_num) hx4
  have hc4r : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832381533/2000000000) := cos_encl2 _ (427/1024) (isub (9124219389/10000000000) (1832381533/2000000000) (imul_nn (4571507151/5000000000) (571444547/625000000) pt86.1 hd4.1 (by norm_num)) (imul_px (-18794913/10000000000) (18794913/10000000000) pt86.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (511568933/1250000000) := sin_encl2 _ (427/1024) (iadd (4007649173/10000000000) (511568933/1250000000) (imul_nn (4050078513/10000000000) (1012530531/2500000000) pt86.2 hd4.1 (by norm_num)) (imul_px (-2121467/500000000) (2121467/500000000) pt86.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832381533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (511568933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4512965607/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (183238197/400000000) := imul_nn (4512965607/10000000000) (183238197/400000000) hp4 hc4 (by norm_num)
  have hi4 : (198223893/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (102313811/500000000) := imul_nn (198223893/1000000000) (102313811/500000000) hp4 hs4 (by norm_num)
  have hS4 : (294662931/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2532846583/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (729475579/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (616545423/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9163978529613589561/409600000000000000) := imul_nn (5724770654524775019/256000000000000000) (9163978529613589561/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841661/524288) (1847299/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7205/2048) (2819/524288) (by norm_num) hx5
  have hc5r : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9279766223/10000000000) := cos_encl2 _ (7205/2048) (isub (-4659717839/5000000000) (-9279766223/10000000000) (imul_py (-1859933633/2000000000) (-1162441717/1250000000) pt89.1 hd5.1 (by norm_num)) (imul_nx (-19767513/10000000000) (19767513/10000000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1813189471/5000000000) := sin_encl2 _ (7205/2048) (iadd (-3726437293/10000000000) (-1813189471/5000000000) (imul_py (-367643469/1000000000) (-735276309/2000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-50002603/10000000000) (50002603/10000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9279766223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1813189471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-833555991/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4098181727/10000000000) := imul_px (-833555991/2000000000) (-4098181727/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1666514067/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-800750771/5000000000) := imul_px (-1666514067/10000000000) (-800750771/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1810476507/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-195666893/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1251388249/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1481225573/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp93 rp94 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20404198483685379871/819200000000000000) := imul_nn (6373288432040869397/256000000000000000) (20404198483685379871/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6352685/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12395/2048) (6445/1048576) (by norm_num) hx6
  have hc6r : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218573393/1250000000) := cos_encl2 _ (12395/2048) (isub (4860132949/5000000000) (1218573393/1250000000) (imul_nn (9734334581/10000000000) (9734518461/10000000000) pt92.1 hd6.1 (by norm_num)) (imul_nx (-14068683/10000000000) (14068683/10000000000) pt92.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229043251/10000000000) := sin_encl2 _ (12395/2048) (iadd (-2348751581/10000000000) (-2229043251/10000000000) (imul_py (-457783807/2000000000) (-2288875797/10000000000) pt92.2 hd6.1 (by norm_num)) (imul_px (-29916273/5000000000) (29916273/5000000000) pt92.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1218573393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2229043251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1956559409/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3979845343/10000000000) := imul_nn (1956559409/5000000000) (3979845343/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-958874133/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-56084571/625000000) := imul_px (-958874133/10000000000) (-56084571/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2102642311/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2414510199/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (73128529/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (583872437/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp96 rp97 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27699544494277799889/1024000000000000000) := imul_nn (6921602400186426103/256000000000000000) (27699544494277799889/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998593/524288) (1005375/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/1024) (3391/524288) (by norm_num) hx7
  have hc7r : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163850237/500000000) := cos_encl2 _ (1957/1024) (isub (-27192091/80000000) (-163850237/500000000) (imul_py (-417255371/1250000000) (-3337973147/10000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-60968407/10000000000) (60968407/10000000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1889602769/2000000000) := sin_encl2 _ (1957/1024) (iadd (9404636959/10000000000) (1889602769/2000000000) (imul_nn (4713113409/5000000000) (4713211993/5000000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-21589859/10000000000) (21589859/10000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-163850237/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1889602769/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1284706029/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-243980751/2000000000) := imul_px (-1284706029/10000000000) (-243980751/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3500987291/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (892753731/2500000000) := imul_nn (3500987291/10000000000) (892753731/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (408968141/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (298651611/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3793501407/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4154887361/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118401321941758914653/4096000000000000000) := imul_nn (7396573563751850857/256000000000000000) (118401321941758914653/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3957387/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7715/2048) (7307/1048576) (by norm_num) hx8
  have hc8r : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504107733/625000000) := cos_encl2 _ (7715/2048) (isub (-8147521733/10000000000) (-504107733/625000000) (imul_py (-8106721147/10000000000) (-4053262157/5000000000) pt98.1 hd8.1 (by norm_num)) (imul_nx (-20400293/5000000000) (20400293/5000000000) pt98.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899185101/5000000000) := sin_encl2 _ (7715/2048) (iadd (-5911495707/10000000000) (-2899185101/5000000000) (imul_py (-1171000807/2000000000) (-2927430937/5000000000) pt98.2 hd8.1 (by norm_num)) (imul_nx (-7061459/1250000000) (7061459/1250000000) pt98.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-504107733/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899185101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2880585099/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-87678431/312500000) := imul_px (-2880585099/10000000000) (-87678431/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-522507549/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2016997433/10000000000) := imul_px (-522507549/2500000000) (-2016997433/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2062648817/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-402775837/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1703471211/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (267236241/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125107770208997763229/4096000000000000000) := imul_nn (1953881955395401297/64000000000000000) (125107770208997763229/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2829301/524288) (2837003/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11067/2048) (3851/524288) (by norm_num) hx9
  have hc9r : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286579449/2000000000) := cos_encl2 _ (11067/2048) (isub (3159779489/5000000000) (1286579449/2000000000) (imul_nn (6376142107/10000000000) (1594078529/2500000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-56583129/10000000000) (56583129/10000000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3828186453/5000000000) := sin_encl2 _ (11067/2048) (iadd (-1550050263/2000000000) (-3828186453/5000000000) (imul_py (-1540683203/2000000000) (-3851604103/5000000000) pt101.2 hd9.1 (by norm_num)) (imul_px (-468353/100000000) (468353/100000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286579449/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3828186453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (258833403/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (428860021/2000000000) := imul_nn (258833403/1250000000) (428860021/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2583418337/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2508687787/10000000000) := imul_px (-2583418337/10000000000) (-2508687787/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8018407/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (533196757/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-439973563/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-370797859/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp105 rp106 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65553446305019387391/2048000000000000000) := imul_nn (819029517577649227/25600000000000000) (65553446305019387391/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (605367/1048576) (621385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (599/1024) (8009/1048576) (by norm_num) hx10
  have hc10r : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189755467/5000000000) := cos_encl2 _ (599/1024) (isub (4147459491/5000000000) (4189755467/5000000000) (imul_nn (104213667/125000000) (2084334139/2500000000) pt104.1 hd10.1 (by norm_num)) (imul_px (-21087189/5000000000) (21087189/5000000000) pt104.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5585348541/10000000000) := sin_encl2 _ (599/1024) (iadd (682228337/1250000000) (5585348541/10000000000) (imul_nn (2760753543/5000000000) (5521668151/10000000000) pt104.2 hd10.1 (by norm_num)) (imul_px (-6368039/1000000000) (6368039/1000000000) pt104.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189755467/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5585348541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2576317641/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1324917627/5000000000) := imul_nn (2576317641/10000000000) (1324917627/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (847572787/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (220780389/1250000000) := imul_nn (847572787/5000000000) (220780389/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (161521003/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3183032011/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (50949903/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1395445253/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136533758937917235957/4096000000000000000) := imul_nn (4264656742670236369/128000000000000000) (136533758937917235957/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994077/1048576) (2010787/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3911/2048) (8355/1048576) (by norm_num) hx11
  have hc11r : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3248977481/10000000000) := cos_encl2 _ (3911/2048) (isub (-3399379299/10000000000) (-3248977481/10000000000) (imul_py (-3324231153/10000000000) (-3324125627/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-37574073/5000000000) (37574073/5000000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9457790887/10000000000) := sin_encl2 _ (3911/2048) (iadd (9404516887/10000000000) (9457790887/10000000000) (imul_nn (294718881/312500000) (4715651791/5000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-5297461/2000000000) (5297461/2000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3248977481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9457790887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-512475919/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-961422357/10000000000) := imul_px (-512475919/5000000000) (-961422357/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2782941049/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2851632401/10000000000) := imul_nn (2782941049/10000000000) (2851632401/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (155938421/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1110804827/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3598139497/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2123538827/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp111 rp112 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141488099732329778527/4096000000000000000) := imul_nn (8838812953292583091/256000000000000000) (141488099732329778527/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630657/524288) (1639487/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6387/2048) (4415/524288) (by norm_num) hx12
  have hc12r : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999016547/2000000000) := cos_encl2 _ (6387/2048) (isub (-9999300449/10000000000) (-1999016547/2000000000) (imul_py (-9997368827/10000000000) (-9997014357/10000000000) pt110.1 hd12.1 (by norm_num)) (imul_px (-965811/5000000000) (965811/5000000000) pt110.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62714053/2000000000) := sin_encl2 _ (6387/2048) (iadd (72593779/5000000000) (62714053/2000000000) (imul_nn (57343711/2500000000) (229382979/10000000000) pt110.2 hd12.1 (by norm_num)) (imul_nx (-42093643/5000000000) (42093643/5000000000) pt110.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1999016547/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (62714053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-144327557/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2829856441/10000000000) := imul_px (-144327557/500000000) (-2829856441/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (41106207/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (90519993/10000000000) := imul_nn (41106207/10000000000) (90519993/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-132716693/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-608246787/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (454905713/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4337597647/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp114 rp115 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14604565146455330177/409600000000000000) := imul_nn (9123524864487350643/256000000000000000) (14604565146455330177/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4446017/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4333/1024) (9025/1048576) (by norm_num) hx13
  have hc13r : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-284355207/625000000) := cos_encl2 _ (4333/1024) (isub (-2351232653/5000000000) (-284355207/625000000) (imul_py (-925231997/2000000000) (-4625988633/10000000000) pt113.1 hd13.1 (by norm_num)) (imul_nx (-76305321/10000000000) (76305321/10000000000) pt113.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412721147/5000000000) := sin_encl2 _ (4333/1024) (iadd (-2226351141/2500000000) (-4412721147/5000000000) (imul_py (-4432793809/5000000000) (-221631481/250000000) pt113.2 hd13.1 (by norm_num)) (imul_nx (-19908473/5000000000) (19908473/5000000000) pt113.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-284355207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4412721147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-652114957/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1236820243/10000000000) := imul_px (-652114957/5000000000) (-1236820243/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-493983231/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-239917483/1000000000) := imul_px (-493983231/2000000000) (-239917483/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-657849211/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-184506703/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1169329549/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1938422817/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp117 rp118 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18783160661376759841/512000000000000000) := imul_nn (117339086517976703/3200000000000000) (18783160661376759841/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2753833/524288) (2762967/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10775/2048) (4567/524288) (by norm_num) hx14
  have hc14r : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058261423/2000000000) := cos_encl2 _ (10775/2048) (isub (5142479331/10000000000) (1058261423/2000000000) (imul_nn (5216794257/10000000000) (5216992189/10000000000) pt116.1 hd14.1 (by norm_num)) (imul_nx (-37157463/5000000000) (37157463/5000000000) pt116.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8485526721/10000000000) := sin_encl2 _ (10775/2048) (iadd (-4288369693/5000000000) (-8485526721/10000000000) (imul_py (-8531294891/10000000000) (-533185701/625000000) pt116.2 hd14.1 (by norm_num)) (imul_px (-9088899/2000000000) (9088899/2000000000) pt116.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1058261423/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8485526721/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1346338131/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1414162073/10000000000) := imul_nn (1346338131/10000000000) (1414162073/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-458446251/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2221572019/10000000000) := imul_px (-458446251/2000000000) (-2221572019/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1285058713/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-430904957/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-561450853/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-141574601/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp120 rp121 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602319025002381401/16000000000000000) := imul_nn (9632534565317220947/256000000000000000) (602319025002381401/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6531865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12739/2048) (9497/1048576) (by norm_num) hx15
  have hc15r : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (199717593/200000000) := cos_encl2 _ (12739/2048) (isub (9974071321/10000000000) (199717593/200000000) (imul_nn (155933919/156250000) (1996036031/2000000000) pt119.1 hd15.1 (by norm_num)) (imul_nx (-1139899/2000000000) (1139899/2000000000) pt119.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107774361/2000000000) := sin_encl2 _ (12739/2048) (iadd (-719679499/10000000000) (-107774361/2000000000) (imul_py (-314644279/5000000000) (-314631373/5000000000) pt119.2 hd15.1 (by norm_num)) (imul_px (-90390941/10000000000) (90390941/10000000000) pt119.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (199717593/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-107774361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2521380307/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2578344501/10000000000) := imul_nn (2521380307/10000000000) (2578344501/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-185820553/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-34055821/2500000000) := imul_px (-185820553/10000000000) (-34055821/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (618160797/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (268429943/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1308722259/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-209686243/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp123 rp124 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39467107313915462691/1024000000000000000) := imul_nn (4931049042501780497/128000000000000000) (39467107313915462691/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864765/1048576) (884227/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (427/512) (9731/1048576) (by norm_num) hx16
  have hc16r : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (848504087/1250000000) := cos_encl2 _ (427/512) (isub (1662570569/2500000000) (848504087/1250000000) (imul_nn (1343802563/2000000000) (6719302157/10000000000) pt122.1 hd16.1 (by norm_num)) (imul_px (-68730539/10000000000) (68730539/10000000000) pt122.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7468501147/10000000000) := sin_encl2 _ (427/512) (iadd (7343469229/10000000000) (7468501147/10000000000) (imul_nn (7405825729/10000000000) (7406144647/10000000000) pt122.2 hd16.1 (by norm_num)) (imul_px (-124713/20000000) (124713/20000000) pt122.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (848504087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7468501147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (813472017/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (212126123/1250000000) := imul_nn (813472017/5000000000) (212126123/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (449131817/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (933563089/5000000000) := imul_nn (449131817/2500000000) (933563089/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (715816407/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (240278033/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (487805009/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (361938423/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp126 rp127 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161320334597267843229/4096000000000000000) := imul_nn (2519434966201154183/64000000000000000) (161320334597267843229/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873881/524288) (883815/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3433/2048) (4967/524288) (by norm_num) hx17
  have hc17r : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-479259387/5000000000) := cos_encl2 _ (3433/2048) (isub (-35843409/312500000) (-479259387/5000000000) (imul_py (-526388777/5000000000) (-263182577/2500000000) pt125.1 hd17.1 (by norm_num)) (imul_px (-47105767/5000000000) (47105767/5000000000) pt125.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954402367/10000000000) := sin_encl2 _ (3433/2048) (iadd (1986801697/2000000000) (9954402367/10000000000) (imul_nn (994398229/1000000000) (4972214281/5000000000) pt125.2 hd17.1 (by norm_num)) (imul_nx (-1994761/2000000000) (1994761/2000000000) pt125.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-479259387/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9954402367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-139092941/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-5684641/250000000) := imul_px (-139092941/5000000000) (-5684641/250000000) hp17 hc17 (by norm_num)
  have hi17 : (1178302891/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2414298643/10000000000) := imul_nn (1178302891/5000000000) (2414298643/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1292539873/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (452132861/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2844410791/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (772410467/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp129 rp130 h1 h2
  have hx18r : (1285131542854163971/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8228743876145034967/204800000000000000) := imul_nn (1285131542854163971/32000000000000000) (8228743876145034967/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2580647/1048576) (2600793/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1265/512) (10073/1048576) (by norm_num) hx18
  have hc18r : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7772607187/10000000000) := cos_encl2 _ (1265/512) (isub (-315696433/400000000) (-7772607187/10000000000) (imul_py (-7832689711/10000000000) (-7832328301/10000000000) pt128.1 hd18.1 (by norm_num)) (imul_px (-29860557/5000000000) (29860557/5000000000) pt128.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (314603669/500000000) := sin_encl2 _ (1265/512) (iadd (6141299229/10000000000) (314603669/500000000) (imul_nn (3108271439/5000000000) (6216829731/10000000000) pt128.2 hd18.1 (by norm_num)) (imul_nx (-75243649/10000000000) (75243649/10000000000) pt128.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7772607187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (314603669/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-930130069/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1791114663/10000000000) := imul_px (-930130069/5000000000) (-1791114663/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (707598547/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (11586381/78125000) := imul_nn (707598547/5000000000) (11586381/78125000) hp18 hs18 (by norm_num)
  have hS18 : (90602451/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (73037929/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (851921577/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5345109103/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp132 rp133 h1 h2
  have hx19r : (10473369448891679943/256000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20956676379351118063/512000000000000000) := imul_nn (10473369448891679943/256000000000000000) (20956676379351118063/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1684239/524288) (1694449/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6599/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4979622999/5000000000) := cos_encl2 _ (6599/2048) (isub (-9975392797/10000000000) (-4979622999/5000000000) (imul_py (-9967555653/10000000000) (-4983541571/5000000000) pt131.1 hd19.1 (by norm_num)) (imul_nx (-979643/1250000000) (979643/1250000000) pt131.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141557833/2000000000) := sin_encl2 _ (6599/2048) (iadd (-225483949/2500000000) (-141557833/2000000000) (imul_py (-804881559/10000000000) (-402421701/5000000000) pt131.2 hd19.1 (by norm_num)) (imul_nx (-97054237/10000000000) (97054237/10000000000) pt131.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4979622999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-141557833/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2288513653/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2232847621/10000000000) := imul_px (-2288513653/10000000000) (-2232847621/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-206918407/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-158685241/10000000000) := imul_px (-206918407/10000000000) (-158685241/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-312738809/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-101724849/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2026344739/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2593211931/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp135 rp136 h1 h2
  have hx20r : (10655819697028195293/256000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170573999923941710893/4096000000000000000) := imul_nn (10655819697028195293/256000000000000000) (170573999923941710893/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4115847/1048576) (4136569/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8059/2048) (10361/1048576) (by norm_num) hx20
  have hc20r : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-54242323/78125000) := cos_encl2 _ (8059/2048) (isub (-3542110641/5000000000) (-54242323/78125000) (imul_py (-7013790511/10000000000) (-1402689623/2000000000) pt134.1 hd20.1 (by norm_num)) (imul_nx (-70430771/10000000000) (70430771/10000000000) pt134.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14116467/20000000) := sin_encl2 _ (8059/2048) (iadd (-7197188269/10000000000) (-14116467/20000000) (imul_py (-7127884867/10000000000) (-3563768451/5000000000) pt134.2 hd20.1 (by norm_num)) (imul_nx (-34651701/5000000000) (34651701/5000000000) pt134.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-54242323/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-14116467/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1584081073/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-47393491/312500000) := imul_px (-1584081073/10000000000) (-47393491/312500000) hp20 hc20 (by norm_num)
  have hi20 : (-64373651/400000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1541758849/10000000000) := imul_px (-64373651/400000000) (-1541758849/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1573887559/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-480872777/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2443348203/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3644665013/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp138 rp139 h1 h2
  have hx21r : (10829366310978864917/256000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1083450394259906603/25600000000000000) := imul_nn (10829366310978864917/256000000000000000) (1083450394259906603/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (603337/131072) (606007/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (1181/256) (1335/131072) (by norm_num) hx21
  have hc21r : (-1090808263/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-177610343/2000000000) := cos_encl2 _ (1181/256) (isub (-1090808263/10000000000) (-177610343/2000000000) (imul_py (-989455651/10000000000) (-989404327/10000000000) pt137.1 hd21.1 (by norm_num)) (imul_nx (-25338153/2500000000) (25338153/2500000000) pt137.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9961006321/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940334479/10000000000) := sin_encl2 _ (1181/256) (iadd (-9961006321/10000000000) (-9940334479/10000000000) (imul_py (-2487732119/2500000000) (-2487603081/2500000000) pt137.2 hd21.1 (by norm_num)) (imul_nx (-2015569/2000000000) (2015569/2000000000) pt137.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1090808263/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-177610343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9961006321/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9940334479/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-238034029/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-189233671/10000000000) := imul_px (-238034029/10000000000) (-189233671/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1086835581/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2118171679/10000000000) := imul_px (-1086835581/5000000000) (-2118171679/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3385809147/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2112724779/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (269677041/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (763246667/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp141 rp142 h1 h2
  have hx22r : (10994838006592175761/256000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176000866251820229007/4096000000000000000) := imul_nn (10994838006592175761/256000000000000000) (176000866251820229007/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1376117/262144) (1381515/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (2693/512) (2699/262144) (by norm_num) hx22
  have hc22r : (5116298057/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058481051/2000000000) := cos_encl2 _ (2693/512) (isub (5116298057/10000000000) (1058481051/2000000000) (imul_nn (520421373/1000000000) (2602244791/5000000000) pt140.1 hd22.1 (by norm_num)) (imul_nx (-87915673/10000000000) (87915673/10000000000) pt140.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1074064069/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848489049/1000000000) := sin_encl2 _ (2693/512) (iadd (-1074064069/1250000000) (-848489049/1000000000) (imul_py (-4269463907/5000000000) (-2134618807/2500000000) pt140.2 hd22.1 (by norm_num)) (imul_px (-26792369/5000000000) (26792369/5000000000) pt140.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5116298057/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1058481051/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1074064069/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-848489049/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (33274121/312500000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (112834539/1000000000) := imul_nn (33274121/312500000) (112834539/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-228991391/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-6897743/39062500) := imul_px (-228991391/1250000000) (-6897743/39062500) hp22 hs22 (by norm_num)
  have hS22 : (-92841491/400000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-984379389/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1562254087/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-119664437/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp144 rp145 h1 h2
  have hx23r : (5576476463028314371/128000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178531905160840946133/4096000000000000000) := imul_nn (5576476463028314371/128000000000000000) (178531905160840946133/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6152095/1048576) (6173793/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12037/2048) (10849/1048576) (by norm_num) hx23
  have hc23r : (9146760997/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9228927857/10000000000) := cos_encl2 _ (12037/2048) (isub (9146760997/10000000000) (9228927857/10000000000) (imul_nn (4593799267/5000000000) (114851129/125000000) pt143.1 hd23.1 (by norm_num)) (imul_nx (-40837537/10000000000) (40837537/10000000000) pt143.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-4042087499/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240734293/625000000) := sin_encl2 _ (12037/2048) (iadd (-4042087499/10000000000) (-240734293/625000000) (imul_py (-157880949/400000000) (-1973406231/5000000000) pt143.2 hd23.1 (by norm_num)) (imul_px (-47531887/5000000000) (47531887/5000000000) pt143.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9146760997/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9228927857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-4042087499/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-240734293/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1861078299/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (384873187/2000000000) := imul_nn (1861078299/10000000000) (384873187/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-421417071/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-783709763/10000000000) := imul_px (-421417071/5000000000) (-783709763/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-7186859/156250000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (469993273/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2405088229/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1023038637/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp147 rp148 h1 h2
  have hx24r : (11304337474544282557/256000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (180955207046232771577/4096000000000000000) := imul_nn (11304337474544282557/256000000000000000) (180955207046232771577/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (91679/524288) (102881/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (95/512) (5601/524288) (by norm_num) hx24
  have hc24r : (9808085691/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9848063621/10000000000) := cos_encl2 _ (95/512) (isub (9808085691/10000000000) (9848063621/10000000000) (imul_nn (9827794233/10000000000) (9828355079/10000000000) pt146.1 hd24.1 (by norm_num)) (imul_px (-9854271/5000000000) (9854271/5000000000) pt146.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (869869157/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1949837397/10000000000) := sin_encl2 _ (95/512) (iadd (869869157/5000000000) (1949837397/10000000000) (imul_nn (922367609/5000000000) (1844840493/10000000000) pt146.2 hd24.1 (by norm_num)) (imul_px (-13124613/1250000000) (13124613/1250000000) pt146.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9808085691/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9848063621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (869869157/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1949837397/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1952969507/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (125639301/625000000) := imul_nn (1952969507/10000000000) (125639301/625000000) hp24 hc24 (by norm_num)
  have hi24 : (346413763/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (398009139/10000000000) := imul_nn (346413763/10000000000) (398009139/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1493010531/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1475107681/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1029337233/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-312514749/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1475107681/10000000000) (-4592757/62500000) hM hS24 (by norm_num)
  have e2 := imul_px (-14308943533/5000000000) (-2171122973/2500000000) hT hI24 (by norm_num)
  have e3 := icmul (5858908521/1250000000) (376917903/78125000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (16778273421/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (9706539643/2500000000) := iadd (16778273421/10000000000) (9706539643/2500000000) (iadd (-30092994747/10000000000) (-2354833253/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20744681479/10000000000) (20505653381/5000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (153815853/5000000000) (1029337233/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (1039241289/1250000000) (1194027417/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (1016312491/1000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (4048718093/1250000000) := isub (1016312491/1000000000) (4048718093/1250000000) (isub (9857672123/5000000000) (2543979691/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-125639301/1250000000) (-961227179/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (962651371/2000000000) (43224797/78125000) hT hi24 (by norm_num)
  have hY := iadd (3808142447/10000000000) (4571546837/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5427119169/2000000000) (6986109531/2500000000) hT hr24 (by norm_num)
  have v2 := imul_py (-19900457/1000000000) (-170500523/10000000000) hM hi24 (by norm_num)
  have hYI := isub (1706631023/625000000) (14071721347/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-60467227567/312500000) (-241630115509/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2172050477/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-388969482493/10000000000) (-377516998049/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (0) (17289919/2000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-388969482493/10000000000) (-188715274227/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (218315923/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-38506414691/5000000000) (-33481599027/5000000000) hw hi24 (by norm_num)
  have hZI := isub (33481599027/5000000000) (19362365307/2500000000) g3 g4 (by norm_num)
  have hPR2 : (13141911521/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (8902891153/2500000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-3676085333/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (19005618301/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13141911521/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 24 σ t (1/2) (65/128) (56939/4096) (3424637/16777216) (13141911521/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (56939/4096) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56939/4096) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (19733553656924849073/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (19733553656924849073/2048000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3514905/1048576) (3519975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (2535/1048576) (by norm_num) hx2
  have hc2r : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9769086923/10000000000) := cos_encl2 _ (3435/1024) (isub (-2444832967/2500000000) (-9769086923/10000000000) (imul_py (-4887111839/5000000000) (-9774195113/10000000000) pt149.1 hd2.1 (by norm_num)) (imul_nx (-510819/1000000000) (510819/1000000000) pt149.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044656271/5000000000) := sin_encl2 _ (3435/1024) (iadd (-42731567/200000000) (-1044656271/5000000000) (imul_py (-1056474267/5000000000) (-1056471179/5000000000) pt149.2 hd2.1 (by norm_num)) (imul_nx (-2953727/1250000000) (2953727/1250000000) pt149.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9769086923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1044656271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-691503351/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6870480039/10000000000) := imul_px (-691503351/1000000000) (-6870480039/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1510789397/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-183673513/1250000000) := imul_px (-1510789397/10000000000) (-183673513/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (308496649/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3129519961/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1510789397/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-183673513/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3r : (31276942552210224071/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (31276942552210224071/2048000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2836555/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1387/512) (4021/1048576) (by norm_num) hx3
  have hc3r : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9062609977/10000000000) := cos_encl2 _ (1387/512) (isub (-9094830147/10000000000) (-9062609977/10000000000) (imul_py (-9078753439/10000000000) (-1815737337/2000000000) pt150.1 hd3.1 (by norm_num)) (imul_px (-4019177/2500000000) (4019177/2500000000) pt150.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (845443339/2000000000) := sin_encl2 _ (1387/512) (iadd (4157556833/10000000000) (845443339/2000000000) (imul_nn (4192371351/10000000000) (4192402177/10000000000) pt150.2 hd3.1 (by norm_num)) (imul_nx (-17407259/5000000000) (17407259/5000000000) pt150.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9062609977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (845443339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2625452083/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-259379151/500000000) := imul_px (-2625452083/5000000000) (-259379151/500000000) hp3 hc3 (by norm_num)
  have hi3 : (2379852083/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2440585409/10000000000) := imul_nn (2379852083/10000000000) (2440585409/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-541484419/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2058063059/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (434531343/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (194239461/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4r : (39467107313876174781/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (39467107313876174781/2048000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (110491/262144) (112997/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (873/2048) (1253/262144) (by norm_num) hx4
  have hc4r : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (912490889/1000000000) := cos_encl2 _ (873/2048) (isub (2271319499/2500000000) (912490889/1000000000) (imul_nn (9105041437/10000000000) (9105145449/10000000000) pt151.1 hd4.1 (by norm_num)) (imul_px (-19763441/10000000000) (19763441/10000000000) pt151.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4178291331/10000000000) := sin_encl2 _ (873/2048) (iadd (4091202263/10000000000) (4178291331/10000000000) (imul_nn (206736159/500000000) (2067385207/5000000000) pt151.2 hd4.1 (by norm_num)) (imul_px (-43520917/10000000000) (43520917/10000000000) pt151.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (912490889/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4178291331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4493704653/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4562455533/10000000000) := imul_nn (4493704653/10000000000) (4562455533/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2023565449/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (522286541/2500000000) := imul_nn (2023565449/10000000000) (522286541/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2327766977/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1252196237/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (578525627/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3060343469/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (91639785296032095813/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (91639785296032095813/4096000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1847295/524288) (1852929/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7227/2048) (2817/524288) (by norm_num) hx5
  have hc5r : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-461960833/500000000) := cos_encl2 _ (7227/2048) (isub (-2319982127/2500000000) (-461960833/500000000) (imul_py (-4629819707/5000000000) (-4629752877/5000000000) pt152.1 hd5.1 (by norm_num)) (imul_nx (-10144547/5000000000) (10144547/5000000000) pt152.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931578217/2500000000) := sin_encl2 _ (7227/2048) (iadd (-1912935741/5000000000) (-931578217/2500000000) (imul_py (-3776119429/10000000000) (-3776064921/10000000000) pt152.2 hd5.1 (by norm_num)) (imul_nx (-49752053/10000000000) (49752053/10000000000) pt152.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-461960833/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-931578217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1037527951/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1020068501/2500000000) := imul_px (-1037527951/2500000000) (-1020068501/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-855491203/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-329126983/2000000000) := imul_px (-855491203/5000000000) (-329126983/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1822344827/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-157588153/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1181645729/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (707354277/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp93 rp94 h1 h2
  have hx6r : (102020992418323042619/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (102020992418323042619/4096000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6352179/1048576) (6364877/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12419/2048) (6349/1048576) (by norm_num) hx6
  have hc6r : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (488692009/500000000) := cos_encl2 _ (12419/2048) (isub (4873663157/5000000000) (488692009/500000000) (imul_nn (4880246893/5000000000) (2440168177/2500000000) pt153.1 hd6.1 (by norm_num)) (imul_nx (-822967/625000000) (822967/625000000) pt153.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057774271/5000000000) := sin_encl2 _ (12419/2048) (iadd (-2233787777/10000000000) (-1057774271/5000000000) (imul_py (-543672023/2500000000) (-2174648227/10000000000) pt153.2 hd6.1 (by norm_num)) (imul_px (-11819937/2000000000) (11819937/2000000000) pt153.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (488692009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057774271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3924012617/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (498769357/1250000000) := imul_nn (3924012617/10000000000) (498769357/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-911940341/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-170332641/2000000000) := imul_px (-911940341/10000000000) (-170332641/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (210166779/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1207136663/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (67426347/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (563045349/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp96 rp97 h1 h2
  have hx7r : (110798177977007285881/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (110798177977007285881/4096000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (251295/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (985/512) (865/131072) (by norm_num) hx7
  have hc7r : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848860637/2500000000) := cos_encl2 _ (985/512) (isub (-140774659/400000000) (-848860637/2500000000) (imul_py (-3457442157/10000000000) (-1728683433/5000000000) pt154.1 hd7.1 (by norm_num)) (imul_px (-30962159/5000000000) (30962159/5000000000) pt154.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4703052569/5000000000) := sin_encl2 _ (985/512) (iadd (4680133267/5000000000) (4703052569/5000000000) (imul_nn (9383083669/10000000000) (9383288003/10000000000) pt154.2 hd7.1 (by norm_num)) (imul_nx (-4563427/2000000000) (4563427/2000000000) pt154.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-848860637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4703052569/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-665097999/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-126399363/1000000000) := imul_px (-665097999/5000000000) (-126399363/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (871117469/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (711034983/2000000000) := imul_nn (871117469/2500000000) (711034983/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (48216987/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (71892481/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (117317977/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (514777533/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (118401321941654944039/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (118401321941654944039/4096000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1978573/524288) (1985843/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7743/2048) (3635/524288) (by norm_num) hx8
  have hc8r : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998045701/1250000000) := cos_encl2 _ (7743/2048) (isub (-201681893/250000000) (-998045701/1250000000) (imul_py (-1605183423/2000000000) (-8025724213/10000000000) pt155.1 hd8.1 (by norm_num)) (imul_nx (-8271721/2000000000) (8271721/2000000000) pt155.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5909498697/10000000000) := sin_encl2 _ (7743/2048) (iadd (-376308303/625000000) (-5909498697/10000000000) (imul_py (-298264373/500000000) (-1193028817/2000000000) pt155.2 hd8.1 (by norm_num)) (imul_nx (-13911347/2500000000) (13911347/2500000000) pt155.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-998045701/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5909498697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2852213837/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-347176111/1250000000) := imul_px (-2852213837/10000000000) (-347176111/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-532180521/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1027827069/5000000000) := imul_px (-532180521/2500000000) (-1027827069/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-416148409/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-203391149/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (81272659/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1031283063/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9r : (31276942552223433919/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (31276942552223433919/1024000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5673997/1048576) (5689331/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11097/2048) (7667/1048576) (by norm_num) hx9
  have hc9r : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6544106031/10000000000) := cos_encl2 _ (11097/2048) (isub (1608164629/2500000000) (6544106031/10000000000) (imul_nn (129765911/200000000) (6488468997/10000000000) pt156.1 hd9.1 (by norm_num)) (imul_nx (-27818517/5000000000) (27818517/5000000000) pt156.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512308783/2000000000) := sin_encl2 _ (11097/2048) (iadd (-7656632369/10000000000) (-1512308783/2000000000) (imul_py (-1521837969/2000000000) (-7608986439/10000000000) pt156.2 hd9.1 (by norm_num)) (imul_px (-11860631/2500000000) (11860631/2500000000) pt156.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6544106031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512308783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (526931357/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1090684859/5000000000) := imul_nn (526931357/2500000000) (1090684859/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2552212007/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-154851007/625000000) := imul_px (-2552212007/10000000000) (-154851007/625000000) hp9 hs9 (by norm_num)
  have hS9 : (26983383/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (277120263/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-926758827/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-207524993/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp105 rp106 h1 h2
  have hx10r : (13110689260993469029/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (13110689260993469029/409600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (621195/1048576) (637301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1229/2048) (8053/1048576) (by norm_num) hx10
  have hc10r : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8296175091/10000000000) := cos_encl2 _ (1229/2048) (isub (820919093/1000000000) (8296175091/10000000000) (imul_nn (8252561319/10000000000) (4126402351/5000000000) pt157.1 hd10.1 (by norm_num)) (imul_px (-43370389/10000000000) (43370389/10000000000) pt157.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2855305869/5000000000) := sin_encl2 _ (1229/2048) (iadd (2791841559/5000000000) (2855305869/5000000000) (imul_nn (5647064157/10000000000) (5647230699/10000000000) pt157.2 hd10.1 (by norm_num)) (imul_px (-63381039/10000000000) (63381039/10000000000) pt157.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8296175091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2855305869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2549691379/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (524696427/2000000000) := imul_nn (2549691379/10000000000) (524696427/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1734235301/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (112865927/625000000) := imul_nn (1734235301/10000000000) (112865927/625000000) hp10 hs10 (by norm_num)
  have hS10 : (1288337381/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3177722661/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (403738237/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (695402423/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11r : (68266879468906547263/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (68266879468906547263/2048000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2010395/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3943/2048) (8421/1048576) (by norm_num) hx11
  have hc11r : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697878071/5000000000) := cos_encl2 _ (3943/2048) (isub (-3546498907/10000000000) (-1697878071/5000000000) (imul_py (-1735591747/5000000000) (-694214311/2000000000) pt158.1 hd11.1 (by norm_num)) (imul_px (-75315413/10000000000) (75315413/10000000000) pt158.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9406090023/10000000000) := sin_encl2 _ (3943/2048) (iadd (9350034201/10000000000) (9406090023/10000000000) (imul_nn (9377910899/10000000000) (375128533/400000000) pt158.2 hd11.1 (by norm_num)) (imul_nx (-13938349/5000000000) (13938349/5000000000) pt158.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1697878071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9406090023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1069310087/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-502428209/5000000000) := imul_px (-1069310087/10000000000) (-502428209/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (553363757/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2836043997/10000000000) := imul_nn (553363757/2000000000) (2836043997/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (60294587/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2172866243/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3574295259/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4226848843/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp111 rp112 h1 h2
  have hx12r : (141488099732225580157/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (141488099732225580157/4096000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1639477/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6421/2048) (4299/524288) (by norm_num) hx12
  have hc12r : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998943179/10000000000) := cos_encl2 _ (6421/2048) (isub (-5000159429/5000000000) (-9998943179/10000000000) (imul_py (-9999799103/10000000000) (-4999731467/5000000000) pt159.1 hd12.1 (by norm_num)) (imul_px (-103951/2000000000) (103951/2000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817279/125000000) := sin_encl2 _ (6421/2048) (iadd (-9305177/5000000000) (1817279/125000000) (imul_nn (63384917/10000000000) (63387049/10000000000) pt159.2 hd12.1 (by norm_num)) (imul_nx (-81995271/10000000000) (81995271/10000000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9998943179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1817279/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2886845129/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-707737357/2500000000) := imul_px (-2886845129/10000000000) (-707737357/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-107447/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (41968287/10000000000) := imul_px (-107447/200000000) (41968287/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-689740227/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-131616637/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3568922909/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (426881713/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp114 rp115 h1 h2
  have hx13r : (146045651464449046461/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (146045651464449046461/4096000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1111341/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (2175/512) (2259/262144) (by norm_num) hx13
  have hc13r : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4401130763/10000000000) := cos_encl2 _ (2175/512) (isub (-4555396237/10000000000) (-4401130763/10000000000) (imul_py (-4478346641/10000000000) (-4478180359/10000000000) pt160.1 hd13.1 (by norm_num)) (imul_nx (-19262399/2500000000) (19262399/2500000000) pt160.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-556390011/625000000) := sin_encl2 _ (2175/512) (iadd (-8979755581/10000000000) (-556390011/625000000) (imul_py (-8941163871/10000000000) (-4470415943/5000000000) pt160.2 hd13.1 (by norm_num)) (imul_nx (-3859171/1000000000) (3859171/1000000000) pt160.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4401130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-556390011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-78965017/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1196436597/10000000000) := imul_px (-78965017/625000000) (-1196436597/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-622634357/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1210026073/5000000000) := imul_px (-622634357/2500000000) (-1210026073/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1321460363/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-927259891/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1078385481/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (231095623/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp117 rp118 h1 h2
  have hx14r : (1878316066136372081/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (1878316066136372081/51200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2762961/524288) (2772271/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10811/2048) (4655/524288) (by norm_num) hx14
  have hc14r : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (170033239/312500000) := cos_encl2 _ (10811/2048) (isub (1322752537/2500000000) (170033239/312500000) (imul_nn (2682965571/5000000000) (2683071327/5000000000) pt161.1 hd14.1 (by norm_num)) (imul_nx (-37460497/5000000000) (37460497/5000000000) pt161.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4195149823/5000000000) := sin_encl2 _ (10811/2048) (iadd (-2121480269/2500000000) (-4195149823/5000000000) (imul_py (-4219138331/5000000000) (-421897203/500000000) pt161.2 hd14.1 (by norm_num)) (imul_px (-23822207/5000000000) (23822207/5000000000) pt161.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (170033239/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4195149823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1385224569/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (363546553/2500000000) := imul_nn (1385224569/10000000000) (363546553/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-566989757/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-439328177/2000000000) := imul_px (-566989757/2500000000) (-439328177/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1257696157/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-40033357/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1189573547/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-347875901/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp120 rp121 h1 h2
  have hx15r : (154193670400505269469/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (154193670400505269469/4096000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3265641/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12775/2048) (4759/524288) (by norm_num) hx15
  have hc15r : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249227291/1250000000) := cos_encl2 _ (12775/2048) (isub (9985169023/10000000000) (1249227291/1250000000) (imul_nn (312165247/312500000) (9989699447/10000000000) pt162.1 hd15.1 (by norm_num)) (imul_nx (-4118881/10000000000) (4118881/10000000000) pt162.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363071601/10000000000) := sin_encl2 _ (12775/2048) (iadd (-272222371/5000000000) (-363071601/10000000000) (imul_py (-453767519/10000000000) (-56718603/1250000000) pt162.2 hd15.1 (by norm_num)) (imul_px (-90677223/10000000000) (90677223/10000000000) pt162.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1249227291/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363071601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1262092867/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (129019713/500000000) := imul_nn (1262092867/5000000000) (129019713/500000000) hp15 hc15 (by norm_num)
  have hi15 : (-35143777/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-91782137/10000000000) := imul_px (-35143777/2500000000) (-91782137/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1266489577/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (218006069/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-266029731/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-219829019/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp123 rp124 h1 h2
  have hx16r : (78934214627778712319/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (78934214627778712319/2048000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (883773/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1745/2048) (9667/1048576) (by norm_num) hx16
  have hc16r : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6653796923/10000000000) := cos_encl2 _ (1745/2048) (isub (6514744209/10000000000) (6653796923/10000000000) (imul_nn (3292065329/5000000000) (3292205237/5000000000) pt163.1 hd16.1 (by norm_num)) (imul_px (-69386449/10000000000) (69386449/10000000000) pt163.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1896756463/2500000000) := sin_encl2 _ (1745/2048) (iadd (3732650207/5000000000) (1896756463/2500000000) (imul_nn (7526003211/10000000000) (1505264611/2000000000) pt163.2 hd16.1 (by norm_num)) (imul_px (-60702797/10000000000) (60702797/10000000000) pt163.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6653796923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1896756463/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (796892807/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (207931253/1250000000) := imul_nn (796892807/5000000000) (207931253/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1826332397/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (237094671/1250000000) := imul_nn (1826332397/10000000000) (237094671/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (2860275191/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1921755357/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (248091871/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (145709933/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp126 rp127 h1 h2
  have hx17r : (40330083649290840041/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (40330083649290840041/1024000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1767617/1048576) (1787711/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (217/128) (10047/1048576) (by norm_num) hx17
  have hc17r : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146815817/10000000000) := cos_encl2 _ (217/128) (isub (-41781891/312500000) (-1146815817/10000000000) (imul_py (-124194667/1000000000) (-1241889659/10000000000) pt164.1 hd17.1 (by norm_num)) (imul_px (-47536921/5000000000) (47536921/5000000000) pt164.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986895703/2000000000) := sin_encl2 _ (217/128) (iadd (9910223447/10000000000) (1986895703/2000000000) (imul_nn (9922123241/10000000000) (9922578721/10000000000) pt164.2 hd17.1 (by norm_num)) (imul_nx (-5949897/5000000000) (5949897/5000000000) pt164.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1146815817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1986895703/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-3242753/100000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-17003413/625000000) := imul_px (-3242753/100000000) (-17003413/625000000) hp17 hc17 (by norm_num)
  have hi17 : (47019267/200000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (602366599/2500000000) := imul_nn (47019267/200000000) (602366599/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2535999891/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1785728053/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (711786773/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1933282863/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp129 rp130 h1 h2
  have hx18r : (20571859690349519917/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4116322939009097999/102400000000000000) := imul_nn (20571859690349519917/512000000000000000) (4116322939009097999/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (650151/262144) (655193/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (5099/2048) (2521/262144) (by norm_num) hx18
  have hc18r : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1972735133/2500000000) := cos_encl2 _ (5099/2048) (isub (-8007990441/10000000000) (-1972735133/2500000000) (imul_py (-7949649291/10000000000) (-3974640841/5000000000) pt165.1 hd18.1 (by norm_num)) (imul_px (-1166823/200000000) (1166823/200000000) pt165.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1228600899/2000000000) := sin_encl2 _ (5099/2048) (iadd (1497455691/2500000000) (1228600899/2000000000) (imul_nn (1516568341/2500000000) (1213310779/2000000000) pt165.2 hd18.1 (by norm_num)) (imul_nx (-382253/50000000) (382253/50000000) pt165.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1972735133/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1228600899/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-188750253/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-454595831/2500000000) := imul_px (-188750253/1000000000) (-454595831/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (1380290953/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (11583367/80000000) := imul_nn (1380290953/10000000000) (11583367/80000000) hp18 hs18 (by norm_num)
  have hS18 : (648497361/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (876536391/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (845487609/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5314486601/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp132 rp133 h1 h2
  have hx19r : (167653411034704347561/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10483306930452903911/256000000000000000) := imul_nn (167653411034704347561/4096000000000000000) (10483306930452903911/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (847221/262144) (852363/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6639/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9939655023/10000000000) := cos_encl2 _ (6639/2048) (isub (-4979868429/5000000000) (-9939655023/10000000000) (imul_py (-9949935209/10000000000) (-310920521/312500000) pt166.1 hd19.1 (by norm_num)) (imul_nx (-9801649/10000000000) (9801649/10000000000) pt166.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90176157/1000000000) := sin_encl2 _ (6639/2048) (iadd (-1096979341/10000000000) (-90176157/1000000000) (imul_py (-999394489/10000000000) (-499673211/5000000000) pt166.2 hd19.1 (by norm_num)) (imul_nx (-24396213/2500000000) (24396213/2500000000) pt166.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9939655023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-90176157/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2284921931/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1114227677/5000000000) := imul_px (-2284921931/10000000000) (-1114227677/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-15729031/625000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-40434711/2000000000) := imul_px (-15729031/625000000) (-40434711/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-163642457/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-118845643/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3975773549/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2556156523/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp135 rp136 h1 h2
  have hx20r : (170573999923837057011/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85327442347663846421/2048000000000000000) := imul_nn (170573999923837057011/4096000000000000000) (85327442347663846421/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4136101/1048576) (4157275/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8099/2048) (10587/1048576) (by norm_num) hx20
  have hc20r : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3399779229/5000000000) := cos_encl2 _ (8099/2048) (isub (-1736645367/2500000000) (-3399779229/5000000000) (imul_py (-6873245129/10000000000) (-6872894797/10000000000) pt167.1 hd20.1 (by norm_num)) (imul_nx (-73336339/10000000000) (73336339/10000000000) pt167.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7193738473/10000000000) := sin_encl2 _ (8099/2048) (iadd (-293316033/400000000) (-7193738473/10000000000) (imul_py (-7263504761/10000000000) (-7263134537/10000000000) pt167.2 hd20.1 (by norm_num)) (imul_nx (-2168627/312500000) (2168627/312500000) pt167.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3399779229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7193738473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-776651927/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-7426277/50000000) := imul_px (-776651927/5000000000) (-7426277/50000000) hp20 hc20 (by norm_num)
  have hi20 : (-327937509/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-314271551/2000000000) := imul_px (-327937509/2000000000) (-314271551/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-398716053/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-490159493/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (584021501/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3540955291/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp138 rp139 h1 h2
  have hx21r : (173352063081480345659/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (541982078710636291/12800000000000000) := imul_nn (173352063081480345659/4096000000000000000) (541982078710636291/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4847739/1048576) (4868997/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9489/2048) (10629/1048576) (by norm_num) hx21
  have hc21r : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-688967983/10000000000) := cos_encl2 _ (9489/2048) (isub (-111388369/1250000000) (-688967983/10000000000) (imul_py (-790057763/10000000000) (-197504293/2500000000) pt168.1 hd21.1 (by norm_num)) (imul_nx (-101049189/10000000000) (101049189/10000000000) pt168.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9960220931/10000000000) := sin_encl2 _ (9489/2048) (iadd (-4988375043/5000000000) (-9960220931/10000000000) (imul_py (-9968741583/10000000000) (-4984114717/5000000000) pt168.2 hd21.1 (by norm_num)) (imul_nx (-8008503/10000000000) (8008503/10000000000) pt168.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-688967983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9960220931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-194455603/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-146811203/10000000000) := imul_px (-194455603/10000000000) (-146811203/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-136069171/625000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-424481851/2000000000) := imul_px (-136069171/625000000) (-424481851/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3384184027/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-84297967/400000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (39744817/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (354636509/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp141 rp142 h1 h2
  have hx22r : (176000866251715461247/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88042162199030463879/2048000000000000000) := imul_nn (176000866251715461247/4096000000000000000) (88042162199030463879/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5525833/1048576) (5547703/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5407/1024) (10935/1048576) (by norm_num) hx22
  have hc22r : (5290289287/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1366603387/2500000000) := cos_encl2 _ (5407/1024) (isub (5290289287/10000000000) (1366603387/2500000000) (imul_nn (2689102593/5000000000) (5378497649/10000000000) pt169.1 hd22.1 (by norm_num)) (imul_nx (-87915899/10000000000) (87915899/10000000000) pt169.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-848649633/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4186929679/5000000000) := sin_encl2 _ (5407/1024) (iadd (-848649633/1000000000) (-4186929679/5000000000) (imul_py (-8430407051/10000000000) (-8429948637/10000000000) pt169.2 hd22.1 (by norm_num)) (imul_px (-56089279/10000000000) (56089279/10000000000) pt169.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5290289287/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1366603387/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-848649633/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4186929679/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (275245459/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1165444109/10000000000) := imul_nn (275245459/2500000000) (1165444109/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1809328377/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-348543021/2000000000) := imul_px (-1809328377/10000000000) (-348543021/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2283202191/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-471002533/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1650349109/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-324169069/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp144 rp145 h1 h2
  have hx23r : (89265952580368060717/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89308281752335528701/2048000000000000000) := imul_nn (89265952580368060717/2048000000000000000) (89308281752335528701/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6173431/1048576) (6195465/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12079/2048) (11017/1048576) (by norm_num) hx23
  have hc23r : (2306776081/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4653289507/5000000000) := cos_encl2 _ (12079/2048) (isub (2306776081/2500000000) (4653289507/5000000000) (imul_nn (9266585921/10000000000) (9267097417/10000000000) pt170.1 hd23.1 (by norm_num)) (imul_nx (-39481597/10000000000) (39481597/10000000000) pt170.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-3855145291/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28595359/78125000) := sin_encl2 _ (12079/2048) (iadd (-3855145291/10000000000) (-28595359/78125000) (imul_py (-3757779327/10000000000) (-939392979/2500000000) pt170.2 hd23.1 (by norm_num)) (imul_px (-24341491/2500000000) (24341491/2500000000) pt170.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2306776081/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4653289507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-3855145291/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-28595359/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (46935641/250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1940557333/10000000000) := imul_nn (46935641/250000000) (1940557333/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-50240873/625000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-372368419/5000000000) := imul_px (-50240873/625000000) (-372368419/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-405776551/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (998552267/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2454203077/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1068905907/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp147 rp148 h1 h2
  have hx24r : (180955207046127889939/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90520507249826095169/2048000000000000000) := imul_nn (180955207046127889939/4096000000000000000) (90520507249826095169/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (205423/1048576) (227729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (423/2048) (11153/1048576) (by norm_num) hx24
  have hc24r : (9765090851/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809269943/10000000000) := cos_encl2 _ (423/2048) (isub (9765090851/10000000000) (9809269943/10000000000) (imul_nn (9786903579/10000000000) (1957491443/2000000000) pt171.1 hd24.1 (by norm_num)) (imul_px (-2726591/1250000000) (2726591/1250000000) pt171.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (486639287/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2154878397/10000000000) := sin_encl2 _ (423/2048) (iadd (486639287/2500000000) (2154878397/10000000000) (imul_nn (205065977/1000000000) (82031031/400000000) pt171.2 hd24.1 (by norm_num)) (imul_px (-52051311/5000000000) (52051311/5000000000) pt171.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9765090851/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9809269943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (486639287/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2154878397/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1944408447/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (400462017/2000000000) := imul_nn (1944408447/10000000000) (400462017/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (387595181/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (54982873/1250000000) := imul_nn (387595181/10000000000) (54982873/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (192328987/1250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (187553897/625000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-258325987/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-629042923/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp173 rp174 h1 h2
  have hx25r : (22909946324014586173/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (91683240119746546817/2048000000000000000) := imul_nn (22909946324014586173/512000000000000000) (91683240119746546817/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (800783/1048576) (823281/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (793/1024) (11249/1048576) (by norm_num) hx25
  have hc25r : (7072877873/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7223328811/10000000000) := cos_encl2 _ (793/1024) (isub (7072877873/10000000000) (7223328811/10000000000) (imul_nn (7147897671/10000000000) (7148309013/10000000000) pt172.1 hd25.1 (by norm_num)) (imul_px (-37509899/5000000000) (37509899/5000000000) pt172.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (691588487/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7069659711/10000000000) := sin_encl2 _ (793/1024) (iadd (691588487/1000000000) (7069659711/10000000000) (imul_nn (6992571089/10000000000) (1748243373/2500000000) pt172.2 hd25.1 (by norm_num)) (imul_px (-76686219/10000000000) (76686219/10000000000) pt172.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (7072877873/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (7223328811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (691588487/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (7069659711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1379445109/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (180583371/1250000000) := imul_nn (1379445109/10000000000) (180583371/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (1348826281/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1413933123/10000000000) := imul_nn (1348826281/10000000000) (1413933123/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (583615401/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (111138233/250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-143556323/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3924451/50000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp176 rp177 h1 h2
  have hx26r : (185512758778351356243/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (92800363692491478023/2048000000000000000) := imul_nn (185512758778351356243/4096000000000000000) (92800363692491478023/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1372479/1048576) (1395393/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2703/2048) (11457/1048576) (by norm_num) hx26
  have hc26r : (1188734811/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2589296731/10000000000) := cos_encl2 _ (2703/2048) (isub (1188734811/5000000000) (2589296731/10000000000) (imul_nn (496661811/2000000000) (1241728649/5000000000) pt175.1 hd26.1 (by norm_num)) (imul_px (-105839433/10000000000) (105839433/10000000000) pt175.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (2414750381/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9713849473/10000000000) := sin_encl2 _ (2703/2048) (iadd (2414750381/2500000000) (9713849473/10000000000) (imul_nn (9686136391/10000000000) (4843357303/5000000000) pt175.2 hd26.1 (by norm_num)) (imul_px (-27134867/10000000000) (27134867/10000000000) pt175.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (1188734811/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (2589296731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (2414750381/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9713849473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (454541483/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (253901607/5000000000) := imul_nn (454541483/10000000000) (253901607/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1846676333/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1905043913/10000000000) := imul_nn (1846676333/10000000000) (1905043913/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (421577311/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2476666267/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (564447359/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2689934113/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-2476666267/10000000000) (-829980331/5000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (15692904381/10000000000) (37410836593/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (5909039279/5000000000) (3300720891/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (195580599/78125000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (9790751899/2000000000) := iadd (195580599/78125000) (9790751899/2000000000) (iadd (6608119057/5000000000) (35750875931/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46883184591/10000000000) (6888953641/1000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1344967057/10000000000) (-555627869/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (24006792329/5000000000) (24765570869/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-1046164639/5000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (22220918809/10000000000) := isub (-1046164639/5000000000) (22220918809/10000000000) (isub (2371940623/500000000) (70234503467/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-253901607/10000000000) (-55929909/2500000000) hM hr26 (by norm_num)
  have u2 := imul_nn (6417718733/2500000000) (26494807507/10000000000) hT hi26 (by norm_num)
  have hY := iadd (1016678933/400000000) (26271087871/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1263727417/2000000000) (3531191149/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-952521957/10000000000) (-908911007/10000000000) hM hi26 (by norm_num)
  have hYI := isub (1806887023/2500000000) (1602980851/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1936784384251/10000000000) (-1934873157143/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (434616089/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-19670106703/2000000000) (-43974005713/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (0) (51747671/1250000000) hwi hi26 (by norm_num)
  have hZ := iadd (-19670106703/2000000000) (-43767015029/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (27587431/2500000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-184482965101/5000000000) (-71461689333/2000000000) hw hi26 (by norm_num)
  have hZI := isub (71461689333/2000000000) (184538139963/5000000000) g3 g4 (by norm_num)
  have hPR2 : (11583546667/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (7192943009/2000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2477281013/5000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (9895040779/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11583546667/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (1/2) (65/128) (28483/2048) (3290285/16777216) (11583546667/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (56939/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (56939/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp178 rp179 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19733553656976663563/2048000000000000000) := imul_nn (1232762260624206399/128000000000000000) (19733553656976663563/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1757637/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6861/2048) (1221/524288) (by norm_num) hx2
  have hc2r : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889283723/5000000000) := cos_encl2 _ (6861/2048) (isub (-2447058849/2500000000) (-4889283723/5000000000) (imul_py (-9783414687/10000000000) (-1956677631/2000000000) pt80.1 hd2.1 (by norm_num)) (imul_nx (-4820709/10000000000) (4820709/10000000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511796299/2500000000) := sin_encl2 _ (6861/2048) (iadd (-2092759467/10000000000) (-511796299/2500000000) (imul_py (-2069975139/10000000000) (-517492381/2500000000) pt80.2 hd2.1 (by norm_num)) (imul_nx (-2848041/1250000000) (2848041/1250000000) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4889283723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-511796299/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3441974923/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6840007333/10000000000) := imul_px (-3441974923/5000000000) (-6840007333/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1471812909/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-178998123/1250000000) := imul_px (-1471812909/10000000000) (-178998123/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1558025077/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3159992667/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1471812909/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-178998123/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp180 rp181 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62553885104524134061/4096000000000000000) := imul_nn (1953881955394576073/128000000000000000) (62553885104524134061/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (709353/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2767/1024) (1001/262144) (by norm_num) hx3
  have hc3r : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2258392803/2500000000) := cos_encl2 _ (2767/1024) (isub (-2266531971/2500000000) (-2258392803/2500000000) (imul_py (-4524941269/5000000000) (-4524908279/5000000000) pt83.1 hd3.1 (by norm_num)) (imul_px (-8122673/5000000000) (8122673/5000000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2144461307/5000000000) := sin_encl2 _ (2767/1024) (iadd (2109888713/5000000000) (2144461307/5000000000) (imul_nn (4254334511/10000000000) (4254365529/10000000000) pt83.2 hd3.1 (by norm_num)) (imul_nx (-6911417/2000000000) (6911417/2000000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2258392803/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2144461307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5189599429/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1281692153/2500000000) := imul_px (-5189599429/10000000000) (-1281692153/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2394825031/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1227524619/5000000000) := imul_nn (2394825031/10000000000) (1227524619/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-82941971/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-393355189/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (461506061/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (511532127/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp182 rp183 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3946710731392804621/204800000000000000) := imul_nn (2465524521250066803/128000000000000000) (3946710731392804621/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (221057/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (427/1024) (2433/524288) (by norm_num) hx4
  have hc4r : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832381533/2000000000) := cos_encl2 _ (427/1024) (isub (9124219389/10000000000) (1832381533/2000000000) (imul_nn (4571507151/5000000000) (571444547/625000000) pt86.1 hd4.1 (by norm_num)) (imul_px (-18794913/10000000000) (18794913/10000000000) pt86.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (511568933/1250000000) := sin_encl2 _ (427/1024) (iadd (4007649173/10000000000) (511568933/1250000000) (imul_nn (4050078513/10000000000) (1012530531/2500000000) pt86.2 hd4.1 (by norm_num)) (imul_px (-2121467/500000000) (2121467/500000000) pt86.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832381533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (511568933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (446435177/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4531609483/10000000000) := imul_nn (446435177/1000000000) (4531609483/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1960886177/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2024234003/10000000000) := imul_nn (1960886177/10000000000) (2024234003/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (478160499/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1282416769/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2883898299/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3047298257/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp184 rp185 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9163978529613589561/409600000000000000) := imul_nn (5724770654524775019/256000000000000000) (9163978529613589561/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841661/524288) (1847299/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7205/2048) (2819/524288) (by norm_num) hx5
  have hc5r : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9279766223/10000000000) := cos_encl2 _ (7205/2048) (isub (-4659717839/5000000000) (-9279766223/10000000000) (imul_py (-1859933633/2000000000) (-1162441717/1250000000) pt89.1 hd5.1 (by norm_num)) (imul_nx (-19767513/10000000000) (19767513/10000000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1813189471/5000000000) := sin_encl2 _ (7205/2048) (iadd (-3726437293/10000000000) (-1813189471/5000000000) (imul_py (-367643469/1000000000) (-735276309/2000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-50002603/10000000000) (50002603/10000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9279766223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1813189471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-82314071/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4046974693/10000000000) := imul_px (-82314071/200000000) (-4046974693/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-51427843/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1581490681/10000000000) := imul_px (-51427843/312500000) (-1581490681/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-344980211/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-296428231/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1238207323/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (183225947/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp186 rp187 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20404198483685379871/819200000000000000) := imul_nn (6373288432040869397/256000000000000000) (20404198483685379871/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6352685/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12395/2048) (6445/1048576) (by norm_num) hx6
  have hc6r : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218573393/1250000000) := cos_encl2 _ (12395/2048) (isub (4860132949/5000000000) (1218573393/1250000000) (imul_nn (9734334581/10000000000) (9734518461/10000000000) pt92.1 hd6.1 (by norm_num)) (imul_nx (-14068683/10000000000) (14068683/10000000000) pt92.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229043251/10000000000) := sin_encl2 _ (12395/2048) (iadd (-2348751581/10000000000) (-2229043251/10000000000) (imul_py (-457783807/2000000000) (-2288875797/10000000000) pt92.2 hd6.1 (by norm_num)) (imul_px (-29916273/5000000000) (29916273/5000000000) pt92.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1218573393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2229043251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (120585137/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (39245231/100000000) := imul_nn (120585137/312500000) (39245231/100000000) hp6 hc6 (by norm_num)
  have hi6 : (-472772603/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-17697589/200000000) := imul_px (-472772603/5000000000) (-17697589/200000000) hp6 hs6 (by norm_num)
  have hS6 : (2133823329/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (488476389/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (292662117/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (290464063/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp188 rp189 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27699544494277799889/1024000000000000000) := imul_nn (6921602400186426103/256000000000000000) (27699544494277799889/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998593/524288) (1005375/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/1024) (3391/524288) (by norm_num) hx7
  have hc7r : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163850237/500000000) := cos_encl2 _ (1957/1024) (isub (-27192091/80000000) (-163850237/500000000) (imul_py (-417255371/1250000000) (-3337973147/10000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-60968407/10000000000) (60968407/10000000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1889602769/2000000000) := sin_encl2 _ (1957/1024) (iadd (9404636959/10000000000) (1889602769/2000000000) (imul_nn (4713113409/5000000000) (4713211993/5000000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-21589859/10000000000) (21589859/10000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-163850237/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1889602769/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-632661591/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-150187313/1250000000) := imul_px (-632661591/5000000000) (-150187313/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3448166279/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3517137667/10000000000) := imul_nn (3448166279/10000000000) (3517137667/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (868500147/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1240883441/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (935207099/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4098065793/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp190 rp191 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118401321941758914653/4096000000000000000) := imul_nn (7396573563751850857/256000000000000000) (118401321941758914653/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3957387/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7715/2048) (7307/1048576) (by norm_num) hx8
  have hc8r : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504107733/625000000) := cos_encl2 _ (7715/2048) (isub (-8147521733/10000000000) (-504107733/625000000) (imul_py (-8106721147/10000000000) (-4053262157/5000000000) pt98.1 hd8.1 (by norm_num)) (imul_nx (-20400293/5000000000) (20400293/5000000000) pt98.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899185101/5000000000) := sin_encl2 _ (7715/2048) (iadd (-5911495707/10000000000) (-2899185101/5000000000) (imul_py (-1171000807/2000000000) (-2927430937/5000000000) pt98.2 hd8.1 (by norm_num)) (imul_nx (-7061459/1250000000) (7061459/1250000000) pt98.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-504107733/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899185101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1417083071/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2760497707/10000000000) := imul_px (-1417083071/5000000000) (-2760497707/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2056350573/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-396898981/2000000000) := imul_px (-2056350573/10000000000) (-396898981/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-393133199/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-759807133/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1684477823/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (264196361/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp192 rp193 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125107770208997763229/4096000000000000000) := imul_nn (1953881955395401297/64000000000000000) (125107770208997763229/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2829301/524288) (2837003/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11067/2048) (3851/524288) (by norm_num) hx9
  have hc9r : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286579449/2000000000) := cos_encl2 _ (11067/2048) (isub (3159779489/5000000000) (1286579449/2000000000) (imul_nn (6376142107/10000000000) (1594078529/2500000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-56583129/10000000000) (56583129/10000000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3828186453/5000000000) := sin_encl2 _ (11067/2048) (iadd (-1550050263/2000000000) (-3828186453/5000000000) (imul_py (-1540683203/2000000000) (-3851604103/5000000000) pt101.2 hd9.1 (by norm_num)) (imul_px (-468353/100000000) (468353/100000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286579449/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3828186453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2035425881/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (16467231/78125000) := imul_nn (2035425881/10000000000) (16467231/78125000) hp9 hc9 (by norm_num)
  have hi9 : (-507890061/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1232995817/5000000000) := imul_px (-507890061/2000000000) (-1232995817/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (34879943/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (294095651/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-427486241/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-176210373/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp194 rp195 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65553446305019387391/2048000000000000000) := imul_nn (819029517577649227/25600000000000000) (65553446305019387391/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (605367/1048576) (621385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (599/1024) (8009/1048576) (by norm_num) hx10
  have hc10r : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189755467/5000000000) := cos_encl2 _ (599/1024) (isub (4147459491/5000000000) (4189755467/5000000000) (imul_nn (104213667/125000000) (2084334139/2500000000) pt104.1 hd10.1 (by norm_num)) (imul_px (-21087189/5000000000) (21087189/5000000000) pt104.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5585348541/10000000000) := sin_encl2 _ (599/1024) (iadd (682228337/1250000000) (5585348541/10000000000) (imul_nn (2760753543/5000000000) (5521668151/10000000000) pt104.2 hd10.1 (by norm_num)) (imul_px (-6368039/1000000000) (6368039/1000000000) pt104.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189755467/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5585348541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2530386917/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2602593541/10000000000) := imul_nn (2530386917/10000000000) (2602593541/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1664924431/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (173475423/1000000000) := imul_nn (1664924431/10000000000) (173475423/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2600146803/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3190784843/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (809951949/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (345583371/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp196 rp197 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136533758937917235957/4096000000000000000) := imul_nn (4264656742670236369/128000000000000000) (136533758937917235957/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994077/1048576) (2010787/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3911/2048) (8355/1048576) (by norm_num) hx11
  have hc11r : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3248977481/10000000000) := cos_encl2 _ (3911/2048) (isub (-3399379299/10000000000) (-3248977481/10000000000) (imul_py (-3324231153/10000000000) (-3324125627/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-37574073/5000000000) (37574073/5000000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9457790887/10000000000) := sin_encl2 _ (3911/2048) (iadd (9404516887/10000000000) (9457790887/10000000000) (imul_nn (294718881/312500000) (4715651791/5000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-5297461/2000000000) (5297461/2000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3248977481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9457790887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-50296479/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-471789629/5000000000) := imul_px (-50296479/500000000) (-471789629/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1365646133/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (174919279/625000000) := imul_nn (1365646133/5000000000) (174919279/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1594217223/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (449441117/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (708248843/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1045260487/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp198 rp199 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141488099732329778527/4096000000000000000) := imul_nn (8838812953292583091/256000000000000000) (141488099732329778527/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630657/524288) (1639487/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6387/2048) (4415/524288) (by norm_num) hx12
  have hc12r : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999016547/2000000000) := cos_encl2 _ (6387/2048) (isub (-9999300449/10000000000) (-1999016547/2000000000) (imul_py (-9997368827/10000000000) (-9997014357/10000000000) pt110.1 hd12.1 (by norm_num)) (imul_px (-965811/5000000000) (965811/5000000000) pt110.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62714053/2000000000) := sin_encl2 _ (6387/2048) (iadd (72593779/5000000000) (62714053/2000000000) (imul_nn (57343711/2500000000) (229382979/10000000000) pt110.2 hd12.1 (by norm_num)) (imul_nx (-42093643/5000000000) (42093643/5000000000) pt110.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1999016547/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (62714053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2831053561/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-555089853/2000000000) := imul_px (-2831053561/10000000000) (-555089853/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (20157947/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (88779633/10000000000) := imul_nn (20157947/5000000000) (88779633/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-618418169/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3301523/62500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3581560109/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4269821581/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp200 rp201 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14604565146455330177/409600000000000000) := imul_nn (9123524864487350643/256000000000000000) (14604565146455330177/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4446017/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4333/1024) (9025/1048576) (by norm_num) hx13
  have hc13r : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-284355207/625000000) := cos_encl2 _ (4333/1024) (isub (-2351232653/5000000000) (-284355207/625000000) (imul_py (-925231997/2000000000) (-4625988633/10000000000) pt113.1 hd13.1 (by norm_num)) (imul_nx (-76305321/10000000000) (76305321/10000000000) pt113.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412721147/5000000000) := sin_encl2 _ (4333/1024) (iadd (-2226351141/2500000000) (-4412721147/5000000000) (imul_py (-4432793809/5000000000) (-221631481/250000000) pt113.2 hd13.1 (by norm_num)) (imul_nx (-19908473/5000000000) (19908473/5000000000) pt113.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-284355207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4412721147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-79897191/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-303070647/2500000000) := imul_px (-79897191/625000000) (-303070647/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-302614379/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2351576867/10000000000) := imul_px (-302614379/1250000000) (-2351576867/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1257595697/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-435131567/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1160645077/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (959122357/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp202 rp203 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18783160661376759841/512000000000000000) := imul_nn (117339086517976703/3200000000000000) (18783160661376759841/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2753833/524288) (2762967/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10775/2048) (4567/524288) (by norm_num) hx14
  have hc14r : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058261423/2000000000) := cos_encl2 _ (10775/2048) (isub (5142479331/10000000000) (1058261423/2000000000) (imul_nn (5216794257/10000000000) (5216992189/10000000000) pt116.1 hd14.1 (by norm_num)) (imul_nx (-37157463/5000000000) (37157463/5000000000) pt116.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8485526721/10000000000) := sin_encl2 _ (10775/2048) (iadd (-4288369693/5000000000) (-8485526721/10000000000) (imul_py (-8531294891/10000000000) (-533185701/625000000) pt116.2 hd14.1 (by norm_num)) (imul_px (-9088899/2000000000) (9088899/2000000000) pt116.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1058261423/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8485526721/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (659432107/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (277060779/2000000000) := imul_nn (659432107/5000000000) (277060779/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2245454709/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1088118863/5000000000) := imul_px (-2245454709/10000000000) (-1088118863/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-59816359/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-355222373/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-33900301/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-64498253/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp204 rp205 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602319025002381401/16000000000000000) := imul_nn (9632534565317220947/256000000000000000) (602319025002381401/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6531865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12739/2048) (9497/1048576) (by norm_num) hx15
  have hc15r : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (199717593/200000000) := cos_encl2 _ (12739/2048) (isub (9974071321/10000000000) (199717593/200000000) (imul_nn (155933919/156250000) (1996036031/2000000000) pt119.1 hd15.1 (by norm_num)) (imul_nx (-1139899/2000000000) (1139899/2000000000) pt119.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107774361/2000000000) := sin_encl2 _ (12739/2048) (iadd (-719679499/10000000000) (-107774361/2000000000) (imul_py (-314644279/5000000000) (-314631373/5000000000) pt119.2 hd15.1 (by norm_num)) (imul_px (-90390941/10000000000) (90390941/10000000000) pt119.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (199717593/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-107774361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2468596943/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2524368353/10000000000) := imul_nn (2468596943/10000000000) (2524368353/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-45482627/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-133371543/10000000000) := imul_px (-45482627/2500000000) (-133371543/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1272269763/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (108457299/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-63337007/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-78272911/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp206 rp207 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39467107313915462691/1024000000000000000) := imul_nn (4931049042501780497/128000000000000000) (39467107313915462691/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864765/1048576) (884227/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (427/512) (9731/1048576) (by norm_num) hx16
  have hc16r : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (848504087/1250000000) := cos_encl2 _ (427/512) (isub (1662570569/2500000000) (848504087/1250000000) (imul_nn (1343802563/2000000000) (6719302157/10000000000) pt122.1 hd16.1 (by norm_num)) (imul_px (-68730539/10000000000) (68730539/10000000000) pt122.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7468501147/10000000000) := sin_encl2 _ (427/512) (iadd (7343469229/10000000000) (7468501147/10000000000) (imul_nn (7405825729/10000000000) (7406144647/10000000000) pt122.2 hd16.1 (by norm_num)) (imul_px (-124713/20000000) (124713/20000000) pt122.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (848504087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7468501147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1592082131/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (830322857/5000000000) := imul_nn (1592082131/10000000000) (830322857/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (879015781/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (91355883/500000000) := imul_nn (879015781/5000000000) (91355883/500000000) hp16 hs16 (by norm_num)
  have hS16 : (1432175947/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1914895847/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (245645711/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (287150621/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp208 rp209 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161320334597267843229/4096000000000000000) := imul_nn (2519434966201154183/64000000000000000) (161320334597267843229/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873881/524288) (883815/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3433/2048) (4967/524288) (by norm_num) hx17
  have hc17r : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-479259387/5000000000) := cos_encl2 _ (3433/2048) (isub (-35843409/312500000) (-479259387/5000000000) (imul_py (-526388777/5000000000) (-263182577/2500000000) pt125.1 hd17.1 (by norm_num)) (imul_px (-47105767/5000000000) (47105767/5000000000) pt125.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954402367/10000000000) := sin_encl2 _ (3433/2048) (iadd (1986801697/2000000000) (9954402367/10000000000) (imul_nn (994398229/1000000000) (4972214281/5000000000) pt125.2 hd17.1 (by norm_num)) (imul_nx (-1994761/2000000000) (1994761/2000000000) pt125.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-479259387/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9954402367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-54419211/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-55601957/2500000000) := imul_px (-54419211/2000000000) (-55601957/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (576254039/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (236144671/1000000000) := imul_nn (576254039/2500000000) (236144671/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2592255839/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1803691933/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1398153789/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (759439963/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp210 rp211 h1 h2
  have hx18r : (1285131542854163971/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8228743876145034967/204800000000000000) := imul_nn (1285131542854163971/32000000000000000) (8228743876145034967/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2580647/1048576) (2600793/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1265/512) (10073/1048576) (by norm_num) hx18
  have hc18r : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7772607187/10000000000) := cos_encl2 _ (1265/512) (isub (-315696433/400000000) (-7772607187/10000000000) (imul_py (-7832689711/10000000000) (-7832328301/10000000000) pt128.1 hd18.1 (by norm_num)) (imul_px (-29860557/5000000000) (29860557/5000000000) pt128.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (314603669/500000000) := sin_encl2 _ (1265/512) (iadd (6141299229/10000000000) (314603669/500000000) (imul_nn (3108271439/5000000000) (6216829731/10000000000) pt128.2 hd18.1 (by norm_num)) (imul_nx (-75243649/10000000000) (75243649/10000000000) pt128.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7772607187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (314603669/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1818724491/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1751122643/10000000000) := imul_px (-1818724491/10000000000) (-1751122643/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1383598563/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1449943269/10000000000) := imul_nn (1383598563/10000000000) (1449943269/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (193382837/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1856261223/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4179906141/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1311785771/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp212 rp213 h1 h2
  have hx19r : (10473369448891679943/256000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20956676379351118063/512000000000000000) := imul_nn (10473369448891679943/256000000000000000) (20956676379351118063/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1684239/524288) (1694449/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6599/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4979622999/5000000000) := cos_encl2 _ (6599/2048) (isub (-9975392797/10000000000) (-4979622999/5000000000) (imul_py (-9967555653/10000000000) (-4983541571/5000000000) pt131.1 hd19.1 (by norm_num)) (imul_nx (-979643/1250000000) (979643/1250000000) pt131.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141557833/2000000000) := sin_encl2 _ (6599/2048) (iadd (-225483949/2500000000) (-141557833/2000000000) (imul_py (-804881559/10000000000) (-402421701/5000000000) pt131.2 hd19.1 (by norm_num)) (imul_nx (-97054237/10000000000) (97054237/10000000000) pt131.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4979622999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-141557833/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1118235341/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1091035391/5000000000) := imul_px (-1118235341/5000000000) (-1091035391/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-101106443/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-38769151/2500000000) := imul_px (-101106443/5000000000) (-38769151/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-731469667/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-325809559/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (795538651/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (63650831/125000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp214 rp215 h1 h2
  have hx20r : (10655819697028195293/256000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170573999923941710893/4096000000000000000) := imul_nn (10655819697028195293/256000000000000000) (170573999923941710893/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4115847/1048576) (4136569/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8059/2048) (10361/1048576) (by norm_num) hx20
  have hc20r : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-54242323/78125000) := cos_encl2 _ (8059/2048) (isub (-3542110641/5000000000) (-54242323/78125000) (imul_py (-7013790511/10000000000) (-1402689623/2000000000) pt134.1 hd20.1 (by norm_num)) (imul_nx (-70430771/10000000000) (70430771/10000000000) pt134.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14116467/20000000) := sin_encl2 _ (8059/2048) (iadd (-7197188269/10000000000) (-14116467/20000000) (imul_py (-7127884867/10000000000) (-3563768451/5000000000) pt134.2 hd20.1 (by norm_num)) (imul_nx (-34651701/5000000000) (34651701/5000000000) pt134.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-54242323/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-14116467/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1547437579/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-370377293/2500000000) := imul_px (-1547437579/10000000000) (-370377293/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-786056727/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1506094131/10000000000) := imul_px (-786056727/5000000000) (-1506094131/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3010376913/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1807318731/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2405579801/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3585972349/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp216 rp217 h1 h2
  have hx21r : (10829366310978864917/256000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1083450394259906603/25600000000000000) := imul_nn (10829366310978864917/256000000000000000) (1083450394259906603/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (603337/131072) (606007/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (1181/256) (1335/131072) (by norm_num) hx21
  have hc21r : (-1090808263/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-177610343/2000000000) := cos_encl2 _ (1181/256) (isub (-1090808263/10000000000) (-177610343/2000000000) (imul_py (-989455651/10000000000) (-989404327/10000000000) pt137.1 hd21.1 (by norm_num)) (imul_nx (-25338153/2500000000) (25338153/2500000000) pt137.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9961006321/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940334479/10000000000) := sin_encl2 _ (1181/256) (iadd (-9961006321/10000000000) (-9940334479/10000000000) (imul_py (-2487732119/2500000000) (-2487603081/2500000000) pt137.2 hd21.1 (by norm_num)) (imul_nx (-2015569/2000000000) (2015569/2000000000) pt137.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1090808263/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-177610343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9961006321/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9940334479/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-232439101/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-36957159/2000000000) := imul_px (-232439101/10000000000) (-36957159/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1061289791/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-64637023/312500000) := imul_px (-1061289791/5000000000) (-64637023/312500000) hp21 hs21 (by norm_num)
  have hS21 : (-1621408007/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-996052263/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (283000219/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1517587613/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp218 rp219 h1 h2
  have hx22r : (10994838006592175761/256000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176000866251820229007/4096000000000000000) := imul_nn (10994838006592175761/256000000000000000) (176000866251820229007/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1376117/262144) (1381515/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (2693/512) (2699/262144) (by norm_num) hx22
  have hc22r : (5116298057/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058481051/2000000000) := cos_encl2 _ (2693/512) (isub (5116298057/10000000000) (1058481051/2000000000) (imul_nn (520421373/1000000000) (2602244791/5000000000) pt140.1 hd22.1 (by norm_num)) (imul_nx (-87915673/10000000000) (87915673/10000000000) pt140.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1074064069/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848489049/1000000000) := sin_encl2 _ (2693/512) (iadd (-1074064069/1250000000) (-848489049/1000000000) (imul_py (-4269463907/5000000000) (-2134618807/2500000000) pt140.2 hd22.1 (by norm_num)) (imul_px (-26792369/5000000000) (26792369/5000000000) pt140.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5116298057/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1058481051/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1074064069/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-848489049/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (103936667/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (34419493/312500000) := imul_nn (103936667/1000000000) (34419493/312500000) hp22 hc22 (by norm_num)
  have hi22 : (-894111199/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1723690113/10000000000) := imul_px (-894111199/5000000000) (-1723690113/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2151806/9765625) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-3562723/40000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1505222179/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-82441/4000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp220 rp221 h1 h2
  have hx23r : (5576476463028314371/128000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178531905160840946133/4096000000000000000) := imul_nn (5576476463028314371/128000000000000000) (178531905160840946133/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6152095/1048576) (6173793/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12037/2048) (10849/1048576) (by norm_num) hx23
  have hc23r : (9146760997/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9228927857/10000000000) := cos_encl2 _ (12037/2048) (isub (9146760997/10000000000) (9228927857/10000000000) (imul_nn (4593799267/5000000000) (114851129/125000000) pt143.1 hd23.1 (by norm_num)) (imul_nx (-40837537/10000000000) (40837537/10000000000) pt143.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-4042087499/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240734293/625000000) := sin_encl2 _ (12037/2048) (iadd (-4042087499/10000000000) (-240734293/625000000) (imul_py (-157880949/400000000) (-1973406231/5000000000) pt143.2 hd23.1 (by norm_num)) (imul_px (-47531887/5000000000) (47531887/5000000000) pt143.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9146760997/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9228927857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-4042087499/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-240734293/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (72641717/400000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1877799423/10000000000) := imul_nn (72641717/400000000) (1877799423/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-822438933/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-764745133/10000000000) := imul_px (-822438933/10000000000) (-764745133/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-387406419/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (987118673/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-290957639/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-970847633/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (-30365467/625000000) (190676597/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-3235710353/1000000000) (-539578911/400000000) hT hI23 (by norm_num)
  have e3 := icmul (1670759491/400000000) (43189386729/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (8926036273/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (29890590551/10000000000) := iadd (8926036273/10000000000) (29890590551/10000000000) (iadd (-16421475501/5000000000) (-6649398089/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-53853843/100000000) (1715257267/1250000000) hT hS23 (by norm_num)
  have f2 := imul_nx (235127161/5000000000) (143205713/1250000000) hM hI23 (by norm_num)
  have f3 := icmul (-18916095459/10000000000) (-17589138059/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (2211621611/2000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (32167899273/10000000000) := isub (2211621611/2000000000) (32167899273/10000000000) (isub (-1632757501/2500000000) (6625901907/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-231057351/2500000000) (-879645791/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-11432824807/10000000000) (-2656443787/2500000000) hT hi23 (by norm_num)
  have hY := iadd (-12357054211/10000000000) (-11505420939/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6308266293/2500000000) (26103520837/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (370423423/10000000000) (404794163/10000000000) hM hi23 (by norm_num)
  have hYI := isub (24828271009/10000000000) (12866548707/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1934950061441/10000000000) (-241629962921/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2171020507/10000000000) (4344100953/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-363344810891/10000000000) (-43881038463/1250000000) hw hr23 (by norm_num)
  have g2 := imul_px (-2791217/78125000) (-20753467/1250000000) hwi hi23 (by norm_num)
  have hZ := iadd (-363702086667/10000000000) (-4390179193/125000000) g1 g2 (by norm_num)
  have g3 := imul_nn (394266643/10000000000) (815735027/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (18478533813/1250000000) (79568913197/5000000000) hw hi23 (by norm_num)
  have hZI := isub (-158743559751/10000000000) (-147012535477/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6680492779/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (34796601949/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1191799239/5000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (3844221931/2000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6680492779/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 23 σ t (65/128) (33/64) (56939/4096) (3413641/16777216) (6680492779/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (56939/4096) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56939/4096) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp178 rp179 h1 h2
  have hx2r : (19733553656924849073/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (19733553656924849073/2048000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3514905/1048576) (3519975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (2535/1048576) (by norm_num) hx2
  have hc2r : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9769086923/10000000000) := cos_encl2 _ (3435/1024) (isub (-2444832967/2500000000) (-9769086923/10000000000) (imul_py (-4887111839/5000000000) (-9774195113/10000000000) pt149.1 hd2.1 (by norm_num)) (imul_nx (-510819/1000000000) (510819/1000000000) pt149.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044656271/5000000000) := sin_encl2 _ (3435/1024) (iadd (-42731567/200000000) (-1044656271/5000000000) (imul_py (-1056474267/5000000000) (-1056471179/5000000000) pt149.2 hd2.1 (by norm_num)) (imul_nx (-2953727/1250000000) (2953727/1250000000) pt149.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9769086923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1044656271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-68776881/100000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1366675161/2000000000) := imul_px (-68776881/100000000) (-1366675161/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-150263021/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1461452629/10000000000) := imul_px (-150263021/1000000000) (-1461452629/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (31223119/100000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (633324839/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-150263021/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1461452629/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp180 rp181 h1 h2
  have hx3r : (31276942552210224071/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (31276942552210224071/2048000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2836555/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1387/512) (4021/1048576) (by norm_num) hx3
  have hc3r : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9062609977/10000000000) := cos_encl2 _ (1387/512) (isub (-9094830147/10000000000) (-9062609977/10000000000) (imul_py (-9078753439/10000000000) (-1815737337/2000000000) pt150.1 hd3.1 (by norm_num)) (imul_px (-4019177/2500000000) (4019177/2500000000) pt150.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (845443339/2000000000) := sin_encl2 _ (1387/512) (iadd (4157556833/10000000000) (845443339/2000000000) (imul_nn (4192371351/10000000000) (4192402177/10000000000) pt150.2 hd3.1 (by norm_num)) (imul_nx (-17407259/5000000000) (17407259/5000000000) pt150.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9062609977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (845443339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5206029073/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-642906101/1250000000) := imul_px (-5206029073/10000000000) (-642906101/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (47190267/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (604931941/2500000000) := imul_nn (47190267/200000000) (604931941/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-2083717173/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1976624613/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (42844157/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (191655027/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp182 rp183 h1 h2
  have hx4r : (39467107313876174781/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (39467107313876174781/2048000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (110491/262144) (112997/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (873/2048) (1253/262144) (by norm_num) hx4
  have hc4r : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (912490889/1000000000) := cos_encl2 _ (873/2048) (isub (2271319499/2500000000) (912490889/1000000000) (imul_nn (9105041437/10000000000) (9105145449/10000000000) pt151.1 hd4.1 (by norm_num)) (imul_px (-19763441/10000000000) (19763441/10000000000) pt151.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4178291331/10000000000) := sin_encl2 _ (873/2048) (iadd (4091202263/10000000000) (4178291331/10000000000) (imul_nn (206736159/500000000) (2067385207/5000000000) pt151.2 hd4.1 (by norm_num)) (imul_px (-43520917/10000000000) (43520917/10000000000) pt151.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (912490889/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4178291331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (555662287/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1128327341/2500000000) := imul_nn (555662287/1250000000) (1128327341/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (80070701/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2066642157/10000000000) := imul_nn (80070701/400000000) (2066642157/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2361581123/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2536684751/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (571730133/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (756229323/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp184 rp185 h1 h2
  have hx5r : (91639785296032095813/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (91639785296032095813/4096000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1847295/524288) (1852929/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7227/2048) (2817/524288) (by norm_num) hx5
  have hc5r : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-461960833/500000000) := cos_encl2 _ (7227/2048) (isub (-2319982127/2500000000) (-461960833/500000000) (imul_py (-4629819707/5000000000) (-4629752877/5000000000) pt152.1 hd5.1 (by norm_num)) (imul_nx (-10144547/5000000000) (10144547/5000000000) pt152.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931578217/2500000000) := sin_encl2 _ (7227/2048) (iadd (-1912935741/5000000000) (-931578217/2500000000) (imul_py (-3776119429/10000000000) (-3776064921/10000000000) pt152.2 hd5.1 (by norm_num)) (imul_nx (-49752053/10000000000) (49752053/10000000000) pt152.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-461960833/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-931578217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4098256163/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-503661341/1250000000) := imul_px (-4098256163/10000000000) (-503661341/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1689603683/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-325014521/2000000000) := imul_px (-1689603683/10000000000) (-325014521/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-10854219/62500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1492605977/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (584523491/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1399844687/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp186 rp187 h1 h2
  have hx6r : (102020992418323042619/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (102020992418323042619/4096000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6352179/1048576) (6364877/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12419/2048) (6349/1048576) (by norm_num) hx6
  have hc6r : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (488692009/500000000) := cos_encl2 _ (12419/2048) (isub (4873663157/5000000000) (488692009/500000000) (imul_nn (4880246893/5000000000) (2440168177/2500000000) pt153.1 hd6.1 (by norm_num)) (imul_nx (-822967/625000000) (822967/625000000) pt153.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057774271/5000000000) := sin_encl2 _ (12419/2048) (iadd (-2233787777/10000000000) (-1057774271/5000000000) (imul_py (-543672023/2500000000) (-2174648227/10000000000) pt153.2 hd6.1 (by norm_num)) (imul_px (-11819937/2000000000) (11819937/2000000000) pt153.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (488692009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057774271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1934733377/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3934689303/10000000000) := imul_nn (1934733377/5000000000) (3934689303/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-449631911/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-839824633/10000000000) := imul_px (-449631911/5000000000) (-839824633/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1066395857/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1221041663/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6744579/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (280010027/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp188 rp189 h1 h2
  have hx7r : (110798177977007285881/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (110798177977007285881/4096000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (251295/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (985/512) (865/131072) (by norm_num) hx7
  have hc7r : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848860637/2500000000) := cos_encl2 _ (985/512) (isub (-140774659/400000000) (-848860637/2500000000) (imul_py (-3457442157/10000000000) (-1728683433/5000000000) pt154.1 hd7.1 (by norm_num)) (imul_px (-30962159/5000000000) (30962159/5000000000) pt154.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4703052569/5000000000) := sin_encl2 _ (985/512) (iadd (4680133267/5000000000) (4703052569/5000000000) (imul_nn (9383083669/10000000000) (9383288003/10000000000) pt154.2 hd7.1 (by norm_num)) (imul_nx (-4563427/2000000000) (4563427/2000000000) pt154.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-848860637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4703052569/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-655063413/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-622461587/5000000000) := imul_px (-655063413/5000000000) (-622461587/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3431898069/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1750768321/5000000000) := imul_nn (3431898069/10000000000) (1750768321/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (102833111/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (149645019/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3701681229/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (507694587/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp190 rp191 h1 h2
  have hx8r : (118401321941654944039/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (118401321941654944039/4096000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1978573/524288) (1985843/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7743/2048) (3635/524288) (by norm_num) hx8
  have hc8r : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998045701/1250000000) := cos_encl2 _ (7743/2048) (isub (-201681893/250000000) (-998045701/1250000000) (imul_py (-1605183423/2000000000) (-8025724213/10000000000) pt155.1 hd8.1 (by norm_num)) (imul_nx (-8271721/2000000000) (8271721/2000000000) pt155.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5909498697/10000000000) := sin_encl2 _ (7743/2048) (iadd (-376308303/625000000) (-5909498697/10000000000) (imul_py (-298264373/500000000) (-1193028817/2000000000) pt155.2 hd8.1 (by norm_num)) (imul_nx (-13911347/2500000000) (13911347/2500000000) pt155.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-998045701/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5909498697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2806252067/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-683163213/2500000000) := imul_px (-2806252067/10000000000) (-683163213/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2094418963/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-505632171/2500000000) := imul_px (-2094418963/10000000000) (-505632171/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1983587179/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-15354927/100000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (803631133/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (509757003/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp192 rp193 h1 h2
  have hx9r : (31276942552223433919/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (31276942552223433919/1024000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5673997/1048576) (5689331/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11097/2048) (7667/1048576) (by norm_num) hx9
  have hc9r : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6544106031/10000000000) := cos_encl2 _ (11097/2048) (isub (1608164629/2500000000) (6544106031/10000000000) (imul_nn (129765911/200000000) (6488468997/10000000000) pt156.1 hd9.1 (by norm_num)) (imul_nx (-27818517/5000000000) (27818517/5000000000) pt156.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512308783/2000000000) := sin_encl2 _ (11097/2048) (iadd (-7656632369/10000000000) (-1512308783/2000000000) (imul_py (-1521837969/2000000000) (-7608986439/10000000000) pt156.2 hd9.1 (by norm_num)) (imul_px (-11860631/2500000000) (11860631/2500000000) pt156.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6544106031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512308783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (103592669/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2144244281/10000000000) := imul_nn (103592669/500000000) (2144244281/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1254387543/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2435448777/10000000000) := imul_px (-1254387543/5000000000) (-2435448777/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (88266201/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (608751581/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-45075641/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-79284153/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp194 rp195 h1 h2
  have hx10r : (13110689260993469029/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (13110689260993469029/409600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (621195/1048576) (637301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1229/2048) (8053/1048576) (by norm_num) hx10
  have hc10r : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8296175091/10000000000) := cos_encl2 _ (1229/2048) (isub (820919093/1000000000) (8296175091/10000000000) (imul_nn (8252561319/10000000000) (4126402351/5000000000) pt157.1 hd10.1 (by norm_num)) (imul_px (-43370389/10000000000) (43370389/10000000000) pt157.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2855305869/5000000000) := sin_encl2 _ (1229/2048) (iadd (2791841559/5000000000) (2855305869/5000000000) (imul_nn (5647064157/10000000000) (5647230699/10000000000) pt157.2 hd10.1 (by norm_num)) (imul_px (-63381039/10000000000) (63381039/10000000000) pt157.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8296175091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2855305869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2504235349/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (10306841/40000000) := imul_nn (2504235349/10000000000) (10306841/40000000) hp10 hc10 (by norm_num)
  have hi10 : (340663453/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (354731949/2000000000) := imul_nn (340663453/2000000000) (354731949/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (51850031/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3185461831/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (160360889/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (68861949/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp196 rp197 h1 h2
  have hx11r : (68266879468906547263/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (68266879468906547263/2048000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2010395/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3943/2048) (8421/1048576) (by norm_num) hx11
  have hc11r : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697878071/5000000000) := cos_encl2 _ (3943/2048) (isub (-3546498907/10000000000) (-1697878071/5000000000) (imul_py (-1735591747/5000000000) (-694214311/2000000000) pt158.1 hd11.1 (by norm_num)) (imul_px (-75315413/10000000000) (75315413/10000000000) pt158.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9406090023/10000000000) := sin_encl2 _ (3943/2048) (iadd (9350034201/10000000000) (9406090023/10000000000) (imul_nn (9377910899/10000000000) (375128533/400000000) pt158.2 hd11.1 (by norm_num)) (imul_nx (-13938349/5000000000) (13938349/5000000000) pt158.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1697878071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9406090023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1049464577/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-986207223/10000000000) := imul_px (-1049464577/10000000000) (-986207223/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (84858413/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (347926171/1250000000) := imul_nn (84858413/312500000) (347926171/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1543036973/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (137453413/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3517273661/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1040162087/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp198 rp199 h1 h2
  have hx12r : (141488099732225580157/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (141488099732225580157/4096000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1639477/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6421/2048) (4299/524288) (by norm_num) hx12
  have hc12r : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998943179/10000000000) := cos_encl2 _ (6421/2048) (isub (-5000159429/5000000000) (-9998943179/10000000000) (imul_py (-9999799103/10000000000) (-4999731467/5000000000) pt159.1 hd12.1 (by norm_num)) (imul_px (-103951/2000000000) (103951/2000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817279/125000000) := sin_encl2 _ (6421/2048) (iadd (-9305177/5000000000) (1817279/125000000) (imul_nn (63384917/10000000000) (63387049/10000000000) pt159.2 hd12.1 (by norm_num)) (imul_nx (-81995271/10000000000) (81995271/10000000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9998943179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1817279/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1415670949/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2776521239/10000000000) := imul_px (-1415670949/5000000000) (-2776521239/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-263453/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (41161393/10000000000) := imul_px (-263453/500000000) (41161393/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-51532197/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-577266631/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3512004601/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4201809741/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp200 rp201 h1 h2
  have hx13r : (146045651464449046461/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (146045651464449046461/4096000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1111341/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (2175/512) (2259/262144) (by norm_num) hx13
  have hc13r : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4401130763/10000000000) := cos_encl2 _ (2175/512) (isub (-4555396237/10000000000) (-4401130763/10000000000) (imul_py (-4478346641/10000000000) (-4478180359/10000000000) pt160.1 hd13.1 (by norm_num)) (imul_nx (-19262399/2500000000) (19262399/2500000000) pt160.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-556390011/625000000) := sin_encl2 _ (2175/512) (iadd (-8979755581/10000000000) (-556390011/625000000) (imul_py (-8941163871/10000000000) (-4470415943/5000000000) pt160.2 hd13.1 (by norm_num)) (imul_nx (-3859171/1000000000) (3859171/1000000000) pt160.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4401130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-556390011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1238374647/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-586350063/5000000000) := imul_px (-1238374647/10000000000) (-586350063/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-610281799/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2372039991/10000000000) := imul_px (-610281799/2500000000) (-2372039991/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-631669893/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1749966757/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (214175481/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7319079/40000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp202 rp203 h1 h2
  have hx14r : (1878316066136372081/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (1878316066136372081/51200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2762961/524288) (2772271/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10811/2048) (4655/524288) (by norm_num) hx14
  have hc14r : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (170033239/312500000) := cos_encl2 _ (10811/2048) (isub (1322752537/2500000000) (170033239/312500000) (imul_nn (2682965571/5000000000) (2683071327/5000000000) pt161.1 hd14.1 (by norm_num)) (imul_nx (-37460497/5000000000) (37460497/5000000000) pt161.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4195149823/5000000000) := sin_encl2 _ (10811/2048) (iadd (-2121480269/2500000000) (-4195149823/5000000000) (imul_py (-4219138331/5000000000) (-421897203/500000000) pt161.2 hd14.1 (by norm_num)) (imul_px (-23822207/5000000000) (23822207/5000000000) pt161.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (170033239/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4195149823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1356957119/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1424511279/10000000000) := imul_nn (1356957119/10000000000) (1424511279/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1110838897/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2151815347/10000000000) := imul_px (-1110838897/5000000000) (-2151815347/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1169722453/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-162727739/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1150800389/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-322045597/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp204 rp205 h1 h2
  have hx15r : (154193670400505269469/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (154193670400505269469/4096000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3265641/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12775/2048) (4759/524288) (by norm_num) hx15
  have hc15r : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249227291/1250000000) := cos_encl2 _ (12775/2048) (isub (9985169023/10000000000) (1249227291/1250000000) (imul_nn (312165247/312500000) (9989699447/10000000000) pt162.1 hd15.1 (by norm_num)) (imul_nx (-4118881/10000000000) (4118881/10000000000) pt162.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363071601/10000000000) := sin_encl2 _ (12775/2048) (iadd (-272222371/5000000000) (-363071601/10000000000) (imul_py (-453767519/10000000000) (-56718603/1250000000) pt162.2 hd15.1 (by norm_num)) (imul_px (-90677223/10000000000) (90677223/10000000000) pt162.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1249227291/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363071601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (61783591/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2526375201/10000000000) := imul_nn (61783591/250000000) (2526375201/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-550529/40000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-89860741/10000000000) := imul_px (-550529/40000000) (-89860741/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1301621187/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2200919723/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1288432639/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-205953169/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp206 rp207 h1 h2
  have hx16r : (78934214627778712319/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (78934214627778712319/2048000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (883773/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1745/2048) (9667/1048576) (by norm_num) hx16
  have hc16r : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6653796923/10000000000) := cos_encl2 _ (1745/2048) (isub (6514744209/10000000000) (6653796923/10000000000) (imul_nn (3292065329/5000000000) (3292205237/5000000000) pt163.1 hd16.1 (by norm_num)) (imul_px (-69386449/10000000000) (69386449/10000000000) pt163.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1896756463/2500000000) := sin_encl2 _ (1745/2048) (iadd (3732650207/5000000000) (1896756463/2500000000) (imul_nn (7526003211/10000000000) (1505264611/2000000000) pt163.2 hd16.1 (by norm_num)) (imul_px (-60702797/10000000000) (60702797/10000000000) pt163.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6653796923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1896756463/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (62385369/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1627805851/10000000000) := imul_nn (62385369/400000000) (1627805851/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1787198031/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1856113917/10000000000) := imul_nn (1787198031/10000000000) (1856113917/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (715313853/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1914362787/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31172837/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1444207579/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp208 rp209 h1 h2
  have hx17r : (40330083649290840041/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (40330083649290840041/1024000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1767617/1048576) (1787711/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (217/128) (10047/1048576) (by norm_num) hx17
  have hc17r : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146815817/10000000000) := cos_encl2 _ (217/128) (isub (-41781891/312500000) (-1146815817/10000000000) (imul_py (-124194667/1000000000) (-1241889659/10000000000) pt164.1 hd17.1 (by norm_num)) (imul_px (-47536921/5000000000) (47536921/5000000000) pt164.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986895703/2000000000) := sin_encl2 _ (217/128) (iadd (9910223447/10000000000) (1986895703/2000000000) (imul_nn (9922123241/10000000000) (9922578721/10000000000) pt164.2 hd17.1 (by norm_num)) (imul_nx (-5949897/5000000000) (5949897/5000000000) pt164.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1146815817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1986895703/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-317176519/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-10643957/400000000) := imul_px (-317176519/10000000000) (-10643957/400000000) hp17 hc17 (by norm_num)
  have hi17 : (1149748623/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2356720247/10000000000) := imul_nn (1149748623/5000000000) (2356720247/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2544078893/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3562626649/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1399131319/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1900463913/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp210 rp211 h1 h2
  have hx18r : (20571859690349519917/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4116322939009097999/102400000000000000) := imul_nn (20571859690349519917/512000000000000000) (4116322939009097999/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (650151/262144) (655193/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (5099/2048) (2521/262144) (by norm_num) hx18
  have hc18r : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1972735133/2500000000) := cos_encl2 _ (5099/2048) (isub (-8007990441/10000000000) (-1972735133/2500000000) (imul_py (-7949649291/10000000000) (-3974640841/5000000000) pt165.1 hd18.1 (by norm_num)) (imul_px (-1166823/200000000) (1166823/200000000) pt165.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1228600899/2000000000) := sin_encl2 _ (5099/2048) (iadd (1497455691/2500000000) (1228600899/2000000000) (imul_nn (1516568341/2500000000) (1213310779/2000000000) pt165.2 hd18.1 (by norm_num)) (imul_nx (-382253/50000000) (382253/50000000) pt165.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1972735133/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1228600899/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-922679309/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1777782449/10000000000) := imul_px (-922679309/5000000000) (-1777782449/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1349471807/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (707795943/5000000000) := imul_nn (1349471807/10000000000) (707795943/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (27948811/400000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (8924221/50000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (829546889/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (163016241/312500000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp212 rp213 h1 h2
  have hx19r : (167653411034704347561/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10483306930452903911/256000000000000000) := imul_nn (167653411034704347561/4096000000000000000) (10483306930452903911/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (847221/262144) (852363/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6639/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9939655023/10000000000) := cos_encl2 _ (6639/2048) (isub (-4979868429/5000000000) (-9939655023/10000000000) (imul_py (-9949935209/10000000000) (-310920521/312500000) pt166.1 hd19.1 (by norm_num)) (imul_nx (-9801649/10000000000) (9801649/10000000000) pt166.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90176157/1000000000) := sin_encl2 _ (6639/2048) (iadd (-1096979341/10000000000) (-90176157/1000000000) (imul_py (-999394489/10000000000) (-499673211/5000000000) pt166.2 hd19.1 (by norm_num)) (imul_nx (-24396213/2500000000) (24396213/2500000000) pt166.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9939655023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-90176157/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-3489001/15625000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2722223/12500000) := imul_px (-3489001/15625000) (-2722223/12500000) hp19 hc19 (by norm_num)
  have hi19 : (-245941407/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-98787979/5000000000) := imul_px (-245941407/10000000000) (-98787979/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-306848073/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1964671/50000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1950896519/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2509471877/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp214 rp215 h1 h2
  have hx20r : (170573999923837057011/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85327442347663846421/2048000000000000000) := imul_nn (170573999923837057011/4096000000000000000) (85327442347663846421/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4136101/1048576) (4157275/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8099/2048) (10587/1048576) (by norm_num) hx20
  have hc20r : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3399779229/5000000000) := cos_encl2 _ (8099/2048) (isub (-1736645367/2500000000) (-3399779229/5000000000) (imul_py (-6873245129/10000000000) (-6872894797/10000000000) pt167.1 hd20.1 (by norm_num)) (imul_nx (-73336339/10000000000) (73336339/10000000000) pt167.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7193738473/10000000000) := sin_encl2 _ (8099/2048) (iadd (-293316033/400000000) (-7193738473/10000000000) (imul_py (-7263504761/10000000000) (-7263134537/10000000000) pt167.2 hd20.1 (by norm_num)) (imul_nx (-2168627/312500000) (2168627/312500000) pt167.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3399779229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7193738473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-151737231/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1450897747/10000000000) := imul_px (-151737231/1000000000) (-1450897747/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-100109859/625000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-76750417/500000000) := imul_px (-100109859/625000000) (-76750417/500000000) hp20 hs20 (by norm_num)
  have hS20 : (-122064507/400000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1843831947/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1150017647/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1741967707/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp216 rp217 h1 h2
  have hx21r : (173352063081480345659/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (541982078710636291/12800000000000000) := imul_nn (173352063081480345659/4096000000000000000) (541982078710636291/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4847739/1048576) (4868997/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9489/2048) (10629/1048576) (by norm_num) hx21
  have hc21r : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-688967983/10000000000) := cos_encl2 _ (9489/2048) (isub (-111388369/1250000000) (-688967983/10000000000) (imul_py (-790057763/10000000000) (-197504293/2500000000) pt168.1 hd21.1 (by norm_num)) (imul_nx (-101049189/10000000000) (101049189/10000000000) pt168.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9960220931/10000000000) := sin_encl2 _ (9489/2048) (iadd (-4988375043/5000000000) (-9960220931/10000000000) (imul_py (-9968741583/10000000000) (-4984114717/5000000000) pt168.2 hd21.1 (by norm_num)) (imul_nx (-8008503/10000000000) (8008503/10000000000) pt168.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-688967983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9960220931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-94942487/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-143360453/10000000000) := imul_px (-94942487/5000000000) (-143360453/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2125934403/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-518130677/2500000000) := imul_px (-2125934403/10000000000) (-518130677/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-3241497649/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-4967981/25000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (174100891/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (705706353/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp218 rp219 h1 h2
  have hx22r : (176000866251715461247/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88042162199030463879/2048000000000000000) := imul_nn (176000866251715461247/4096000000000000000) (88042162199030463879/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5525833/1048576) (5547703/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5407/1024) (10935/1048576) (by norm_num) hx22
  have hc22r : (5290289287/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1366603387/2500000000) := cos_encl2 _ (5407/1024) (isub (5290289287/10000000000) (1366603387/2500000000) (imul_nn (2689102593/5000000000) (5378497649/10000000000) pt169.1 hd22.1 (by norm_num)) (imul_nx (-87915899/10000000000) (87915899/10000000000) pt169.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-848649633/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4186929679/5000000000) := sin_encl2 _ (5407/1024) (iadd (-848649633/1000000000) (-4186929679/5000000000) (imul_py (-8430407051/10000000000) (-8429948637/10000000000) pt169.2 hd22.1 (by norm_num)) (imul_px (-56089279/10000000000) (56089279/10000000000) pt169.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5290289287/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1366603387/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-848649633/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4186929679/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1074712673/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1137637343/10000000000) := imul_nn (1074712673/10000000000) (1137637343/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-353231787/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-85056717/500000000) := imul_px (-353231787/2000000000) (-85056717/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-135424061/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-849555057/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-398014511/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-144860817/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp220 rp221 h1 h2
  have hx23r : (89265952580368060717/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89308281752335528701/2048000000000000000) := imul_nn (89265952580368060717/2048000000000000000) (89308281752335528701/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6173431/1048576) (6195465/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12079/2048) (11017/1048576) (by norm_num) hx23
  have hc23r : (2306776081/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4653289507/5000000000) := cos_encl2 _ (12079/2048) (isub (2306776081/2500000000) (4653289507/5000000000) (imul_nn (9266585921/10000000000) (9267097417/10000000000) pt170.1 hd23.1 (by norm_num)) (imul_nx (-39481597/10000000000) (39481597/10000000000) pt170.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-3855145291/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28595359/78125000) := sin_encl2 _ (12079/2048) (iadd (-3855145291/10000000000) (-28595359/78125000) (imul_py (-3757779327/10000000000) (-939392979/2500000000) pt170.2 hd23.1 (by norm_num)) (imul_px (-24341491/2500000000) (24341491/2500000000) pt170.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2306776081/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4653289507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-3855145291/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-28595359/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (366398937/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (378719803/2000000000) := imul_nn (366398937/2000000000) (378719803/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-156880403/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-22709853/312500000) := imul_px (-156880403/2000000000) (-22709853/312500000) hp23 hs23 (by norm_num)
  have hS23 : (-334790291/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (522021979/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2376460059/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-101643693/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp222 rp223 h1 h2
  have hx24r : (180955207046127889939/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90520507249826095169/2048000000000000000) := imul_nn (180955207046127889939/4096000000000000000) (90520507249826095169/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (205423/1048576) (227729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (423/2048) (11153/1048576) (by norm_num) hx24
  have hc24r : (9765090851/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809269943/10000000000) := cos_encl2 _ (423/2048) (isub (9765090851/10000000000) (9809269943/10000000000) (imul_nn (9786903579/10000000000) (1957491443/2000000000) pt171.1 hd24.1 (by norm_num)) (imul_px (-2726591/1250000000) (2726591/1250000000) pt171.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (486639287/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2154878397/10000000000) := sin_encl2 _ (423/2048) (iadd (486639287/2500000000) (2154878397/10000000000) (imul_nn (205065977/1000000000) (82031031/400000000) pt171.2 hd24.1 (by norm_num)) (imul_px (-52051311/5000000000) (52051311/5000000000) pt171.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9765090851/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9809269943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (486639287/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2154878397/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1896725593/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (976604119/5000000000) := imul_nn (1896725593/10000000000) (976604119/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (378090159/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (429076401/10000000000) := imul_nn (378090159/10000000000) (429076401/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (780967651/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (749313049/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-19983699/100000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-587360529/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp224 rp225 h1 h2
  have hx25r : (22909946324014586173/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (91683240119746546817/2048000000000000000) := imul_nn (22909946324014586173/512000000000000000) (91683240119746546817/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (800783/1048576) (823281/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (793/1024) (11249/1048576) (by norm_num) hx25
  have hc25r : (7072877873/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7223328811/10000000000) := cos_encl2 _ (793/1024) (isub (7072877873/10000000000) (7223328811/10000000000) (imul_nn (7147897671/10000000000) (7148309013/10000000000) pt172.1 hd25.1 (by norm_num)) (imul_px (-37509899/5000000000) (37509899/5000000000) pt172.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (691588487/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7069659711/10000000000) := sin_encl2 _ (793/1024) (iadd (691588487/1000000000) (7069659711/10000000000) (imul_nn (6992571089/10000000000) (1748243373/2500000000) pt172.2 hd25.1 (by norm_num)) (imul_px (-76686219/10000000000) (76686219/10000000000) pt172.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (7072877873/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (7223328811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (691588487/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (7069659711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (269037647/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (352197543/2500000000) := imul_nn (269037647/2000000000) (352197543/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (1315329789/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1378819569/10000000000) := imul_nn (1315329789/10000000000) (1378819569/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (2907123537/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (17211103/39062500) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-683040111/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (4946619/62500000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1084299489/5000000000) (-1408137963/10000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-9499527091/10000000000) (11007386639/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (269037647/80000000) (352197543/100000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (10980789903/5000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (1400593843/312500000) := iadd (10980789903/5000000000) (1400593843/312500000) (iadd (-11668126069/10000000000) (2399812169/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20206141/5000000) (15319495211/2500000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-389546247/10000000000) (67236761/2000000000) hM hI25 (by norm_num)
  have f3 := icmul (1315329789/400000000) (1378819569/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (560560897/1000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (14392141183/5000000000) := isub (560560897/1000000000) (14392141183/5000000000) (isub (8015219639/2000000000) (61667527091/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-693388913/10000000000) (-651575551/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (4571140311/2500000000) (19176229387/10000000000) hT hi25 (by norm_num)
  have hY := iadd (17591172331/10000000000) (4631163459/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (747985087/400000000) (19593051987/10000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-678637757/10000000000) (-318556433/5000000000) hM hi25 (by norm_num)
  have hYI := isub (19336740041/10000000000) (1266980609/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-484195790887/2500000000) (-1934871936439/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (543012619/2500000000) (4346160889/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-272852108611/10000000000) (-4066823383/156250000) hw hr25 (by norm_num)
  have g2 := imul_nn (285696269/10000000000) (599257169/10000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-136283206171/5000000000) (-259677439343/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (146090837/5000000000) (4898263/80000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-267047452681/10000000000) (-254499469589/10000000000) hw hi25 (by norm_num)
  have hZI := isub (254791651263/10000000000) (66914933889/2500000000) g3 g4 (by norm_num)
  have hPR2 : (589534909/500000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (35157825347/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1840465199/5000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (4001622293/2000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (589534909/500000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 25 σ t (65/128) (33/64) (28483/2048) (3272117/16777216) (589534909/500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt226.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt226.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt226.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt226.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6907814599/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-274519339/400000000) := imul_px (-6907814599/10000000000) (-274519339/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-772424877/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-751302769/5000000000) := imul_px (-772424877/5000000000) (-751302769/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3092185401/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (125480661/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-772424877/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-751302769/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt227.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt227.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt227.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt227.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2634073239/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2602681893/5000000000) := imul_px (-2634073239/5000000000) (-2602681893/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (585523041/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (240176113/1000000000) := imul_nn (585523041/2500000000) (240176113/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2175961077/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2068347261/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (79724241/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (112394449/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt228.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt228.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt228.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt228.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2237752131/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4544163759/10000000000) := imul_nn (2237752131/5000000000) (4544163759/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (103172279/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2128696921/10000000000) := imul_nn (103172279/500000000) (2128696921/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (459908637/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1237908249/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (286068799/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3027852513/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt229.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt229.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt229.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt229.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4132200773/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2030829679/5000000000) := imul_px (-4132200773/10000000000) (-2030829679/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-438953919/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-337804357/2000000000) := imul_px (-438953919/2500000000) (-337804357/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-458164397/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-79292143/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (552436157/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (167353841/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp93 rp94 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt230.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt230.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt230.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt230.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3934359901/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1999962079/5000000000) := imul_nn (3934359901/10000000000) (1999962079/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2162189/25000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-402930949/5000000000) := imul_px (-2162189/25000000) (-402930949/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2101702313/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1207040649/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (119998357/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (53296883/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp96 rp97 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt231.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt231.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt231.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt231.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1376698081/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1310067507/10000000000) := imul_px (-1376698081/10000000000) (-1310067507/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3466904823/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3537937783/10000000000) := imul_nn (3466904823/10000000000) (3537937783/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (90625529/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1104013791/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3706901537/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4070906613/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt232.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt232.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt232.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt232.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-282330671/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1374295757/5000000000) := imul_px (-282330671/1000000000) (-1374295757/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-16929829/78125000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2093924621/10000000000) := imul_px (-16929829/78125000) (-2093924621/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1049151239/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1644577723/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (61595337/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (247122749/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt233.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt233.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt233.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt233.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1071918903/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (88738807/400000000) := imul_nn (1071918903/5000000000) (88738807/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-315111489/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2445582701/10000000000) := imul_px (-315111489/1250000000) (-2445582701/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1422979/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (143473113/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-981008487/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-468600709/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp105 rp106 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt234.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt234.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt234.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt234.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1261239713/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (649132377/2500000000) := imul_nn (1261239713/5000000000) (649132377/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (11080827/62500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (184504807/1000000000) := imul_nn (11080827/62500000) (184504807/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (1284007377/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (79260549/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (791923833/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1376447361/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt235.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt235.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt235.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt235.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1114770627/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-524700443/5000000000) := imul_px (-1114770627/10000000000) (-524700443/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (687370689/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1409622981/5000000000) := imul_nn (687370689/2500000000) (1409622981/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1453244127/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1060510537/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3541406589/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4195693323/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp111 rp112 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt236.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt236.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt236.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt236.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-288685031/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-707688721/2500000000) := imul_px (-288685031/1000000000) (-707688721/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-26955789/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-523611/1000000000) := imul_px (-26955789/5000000000) (-523611/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1433606183/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-70973381/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3487495011/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4190457213/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp114 rp115 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt237.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt237.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt237.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt237.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-305181127/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-230975593/2000000000) := imul_px (-305181127/2500000000) (-230975593/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-502174603/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2441021469/10000000000) := imul_px (-502174603/2000000000) (-2441021469/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2654330691/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-74584471/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (244155499/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (54669867/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp117 rp118 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt238.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt238.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt238.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt238.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1423083443/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (373049497/2500000000) := imul_nn (1423083443/10000000000) (373049497/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-560849251/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-86881669/400000000) := imul_px (-560849251/2500000000) (-86881669/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-76952953/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-372413787/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-39586719/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-422605981/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp120 rp121 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt239.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt239.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt239.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt239.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2526267201/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1290830667/5000000000) := imul_nn (2526267201/10000000000) (1290830667/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-93775299/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-23162153/5000000000) := imul_px (-93775299/10000000000) (-23162153/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1295019953/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2209247547/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1360550307/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-468930287/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp123 rp124 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt240.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt240.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt240.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt240.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (779415291/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1628783057/10000000000) := imul_nn (779415291/5000000000) (1628783057/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1856011703/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1926859147/10000000000) := imul_nn (1856011703/10000000000) (1926859147/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (570770107/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (959507651/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (123865349/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (72896443/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp126 rp127 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161473328117846927223/4096000000000000000) := imul_nn (20174603919681606577/512000000000000000) (161473328117846927223/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28235/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (1755/1024) (155/16384) (by norm_num) hx17
  have hc17r : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333032741/2500000000) := cos_encl2 _ (1755/1024) (isub (-759735287/5000000000) (-333032741/2500000000) (imul_py (-1425832673/10000000000) (-285153773/2000000000) pt241.1 hd17.1 (by norm_num)) (imul_px (-93637901/10000000000) (93637901/10000000000) pt241.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911317123/10000000000) := sin_encl2 _ (1755/1024) (iadd (9883896157/10000000000) (9911317123/10000000000) (imul_nn (395895407/400000000) (1979565621/2000000000) pt241.2 hd17.1 (by norm_num)) (imul_nx (-6744509/5000000000) (6744509/5000000000) pt241.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-333032741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9911317123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-184262983/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-316016191/10000000000) := imul_px (-184262983/5000000000) (-316016191/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2344717831/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (240384893/1000000000) := imul_nn (2344717831/10000000000) (240384893/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2485324569/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3522014413/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2840179227/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (386177779/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp129 rp130 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8236547879891357029/204800000000000000) := imul_nn (10290807347516208149/256000000000000000) (8236547879891357029/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310281/524288) (1320375/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2569/1024) (5047/524288) (by norm_num) hx18
  have hc18r : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80064213/100000000) := cos_encl2 _ (2569/1024) (isub (-4060328677/5000000000) (-80064213/100000000) (imul_py (-8063726139/10000000000) (-1612670503/2000000000) pt242.1 hd18.1 (by norm_num)) (imul_px (-11386243/2000000000) (11386243/2000000000) pt242.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1198340549/2000000000) := sin_encl2 _ (2569/1024) (iadd (5836179601/10000000000) (1198340549/2000000000) (imul_nn (2956902081/5000000000) (739259773/1250000000) pt242.2 hd18.1 (by norm_num)) (imul_nx (-77624561/10000000000) (77624561/10000000000) pt242.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-80064213/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1198340549/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1914058391/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1844994639/10000000000) := imul_px (-1914058391/10000000000) (-1844994639/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (16811069/125000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (141225869/1000000000) := imul_nn (16811069/125000000) (141225869/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (285633089/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (838509887/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4185064747/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4120341/7812500) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp132 rp133 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20976551342460497581/512000000000000000) := imul_nn (83866455443570908017/2048000000000000000) (20976551342460497581/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (852309/262144) (857515/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6679/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916178513/10000000000) := cos_encl2 _ (6679/2048) (isub (-9940370593/10000000000) (-9916178513/10000000000) (imul_py (-9928519287/10000000000) (-9928029819/10000000000) pt243.1 hd19.1 (by norm_num)) (imul_nx (-5925653/5000000000) (5925653/5000000000) pt243.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1094880561/10000000000) := sin_encl2 _ (6679/2048) (iadd (-161514123/1250000000) (-1094880561/10000000000) (imul_py (-1193526193/10000000000) (-149183419/1250000000) pt243.2 hd19.1 (by norm_num)) (imul_nx (-98586791/10000000000) (98586791/10000000000) pt243.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9916178513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1094880561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1140239501/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2223191957/10000000000) := imul_px (-1140239501/5000000000) (-2223191957/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-59286251/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-30683817/1250000000) := imul_px (-59286251/2000000000) (-30683817/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-213651603/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-546172183/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (972158373/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (628570743/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp135 rp136 h1 h2
  have hx20r : (85327442347611494667/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170735769466713674791/4096000000000000000) := imul_nn (85327442347611494667/2048000000000000000) (170735769466713674791/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2078631/524288) (2089049/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (2035/512) (5209/524288) (by norm_num) hx20
  have hc20r : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6652615379/10000000000) := cos_encl2 _ (2035/512) (isub (-6799983813/10000000000) (-6652615379/10000000000) (imul_py (-840808199/1250000000) (-8407667/12500000) pt244.1 hd20.1 (by norm_num)) (imul_nx (-73518221/10000000000) (73518221/10000000000) pt244.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7332444021/10000000000) := sin_encl2 _ (2035/512) (iadd (-746646921/1000000000) (-7332444021/10000000000) (imul_py (-924954903/1250000000) (-7399274007/10000000000) pt244.2 hd20.1 (by norm_num)) (imul_nx (-33414993/5000000000) (33414993/5000000000) pt244.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6652615379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7332444021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1520523601/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-726579011/5000000000) := imul_px (-1520523601/10000000000) (-726579011/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-417388591/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-50051743/312500000) := imul_px (-417388591/2500000000) (-50051743/312500000) hp20 hs20 (by norm_num)
  have hS20 : (-129189457/400000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-399866041/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (277384891/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (428363771/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp138 rp139 h1 h2
  have hx21r : (86717132593649426323/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1084477920582638561/25600000000000000) := imul_nn (86717132593649426323/2048000000000000000) (1084477920582638561/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4868783/1048576) (4889937/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4765/1024) (10577/1048576) (by norm_num) hx21
  have hc21r : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244809499/5000000000) := cos_encl2 _ (4765/1024) (isub (-138207491/2000000000) (-244809499/5000000000) (imul_py (-147585811/2500000000) (-590313209/10000000000) pt245.1 hd21.1 (by norm_num)) (imul_nx (-100694211/10000000000) (100694211/10000000000) pt245.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9976096881/10000000000) := sin_encl2 _ (4765/1024) (iadd (-312141073/312500000) (-9976096881/10000000000) (imul_py (-1996511907/2000000000) (-4991025841/5000000000) pt245.2 hd21.1 (by norm_num)) (imul_nx (-5954801/10000000000) (5954801/10000000000) pt245.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-244809499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9976096881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-4712401/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-104332213/10000000000) := imul_px (-4712401/312500000) (-104332213/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2179673907/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1062896119/5000000000) := imul_px (-2179673907/10000000000) (-1062896119/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3380533257/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1051831209/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (39405221/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (130111793/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp141 rp142 h1 h2
  have hx22r : (88042162198978055159/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176167782544301626509/4096000000000000000) := imul_nn (88042162198978055159/2048000000000000000) (176167782544301626509/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5546943/1048576) (5568577/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10855/2048) (10817/1048576) (by norm_num) hx22
  have hc22r : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2816010243/5000000000) := cos_encl2 _ (10855/2048) (isub (5460047223/10000000000) (2816010243/5000000000) (imul_nn (5545886301/10000000000) (173318169/312500000) pt246.1 hd22.1 (by norm_num)) (imul_nx (-42919539/5000000000) (42919539/5000000000) pt246.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263393341/10000000000) := sin_encl2 _ (10855/2048) (iadd (-2094565937/2500000000) (-8263393341/10000000000) (imul_py (-4160524961/5000000000) (-8320607167/10000000000) pt246.2 hd22.1 (by norm_num)) (imul_px (-28606913/5000000000) (28606913/5000000000) pt246.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (2816010243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8263393341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1136310793/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (300187913/2500000000) := imul_nn (1136310793/10000000000) (300187913/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1786253097/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-171972561/1000000000) := imul_px (-1786253097/10000000000) (-171972561/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-4383247/19531250) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-451455383/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-436711969/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1308149/31250000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp144 rp145 h1 h2
  have hx23r : (44654140876141545749/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178701221848501168671/4096000000000000000) := imul_nn (44654140876141545749/1024000000000000000) (178701221848501168671/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6195451/1048576) (6217477/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6061/1024) (11013/1048576) (by norm_num) hx23
  have hc23r : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381362899/10000000000) := cos_encl2 _ (6061/1024) (isub (4653008617/5000000000) (9381362899/10000000000) (imul_nn (1868686477/2000000000) (2335986937/2500000000) pt247.1 hd23.1 (by norm_num)) (imul_nx (-37415151/10000000000) (37415151/10000000000) pt247.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-866014571/2500000000) := sin_encl2 _ (6061/1024) (iadd (-1830265141/5000000000) (-866014571/2500000000) (imul_py (-142495701/400000000) (-3562196041/10000000000) pt247.2 hd23.1 (by norm_num)) (imul_px (-98137757/10000000000) (98137757/10000000000) pt247.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9381362899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-866014571/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (118342621/625000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1956150863/10000000000) := imul_nn (118342621/625000000) (1956150863/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-763273903/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-352413477/5000000000) := imul_px (-763273903/10000000000) (-352413477/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-21921283/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1053240097/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2510121779/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-561717317/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp147 rp148 h1 h2
  have hx24r : (90520507249773629483/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181126821953071609099/4096000000000000000) := imul_nn (90520507249773629483/2048000000000000000) (181126821953071609099/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (227489/1048576) (249695/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (233/1024) (11103/1048576) (by norm_num) hx24
  have hc24r : (1943562551/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2441532697/2500000000) := cos_encl2 _ (233/1024) (isub (1943562551/2000000000) (2441532697/2500000000) (imul_nn (9741698697/10000000000) (4871122423/5000000000) pt248.1 hd24.1 (by norm_num)) (imul_px (-11942971/5000000000) (11942971/5000000000) pt248.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (16816589/78125000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358964217/10000000000) := sin_encl2 _ (233/1024) (iadd (16816589/78125000) (2358964217/10000000000) (imul_nn (1127840287/5000000000) (451161407/2000000000) pt248.2 hd24.1 (by norm_num)) (imul_px (-51578591/5000000000) (51578591/5000000000) pt248.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1943562551/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (2441532697/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (16816589/78125000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2358964217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (120937157/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1993504337/10000000000) := imul_nn (120937157/625000000) (1993504337/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (428606833/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (240760927/5000000000) := imul_nn (428606833/10000000000) (240760927/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (49507937/312500000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1523372217/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1040757473/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-32095639/500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp173 rp174 h1 h2
  have hx25r : (11460405014961756581/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (183453389886764559307/4096000000000000000) := imul_nn (11460405014961756581/256000000000000000) (183453389886764559307/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (822799/1048576) (845297/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1629/2048) (11249/1048576) (by norm_num) hx25
  have hc25r : (3461451529/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7076532371/10000000000) := cos_encl2 _ (1629/2048) (isub (3461451529/5000000000) (7076532371/10000000000) (imul_nn (6999516313/10000000000) (1749979779/2500000000) pt249.1 hd25.1 (by norm_num)) (imul_px (-15322651/2000000000) (15322651/2000000000) pt249.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1766500613/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (360830101/500000000) := sin_encl2 _ (1629/2048) (iadd (1766500613/2500000000) (360830101/500000000) (imul_nn (7141096761/10000000000) (7141507711/10000000000) pt249.2 hd25.1 (by norm_num)) (imul_px (-75094309/10000000000) (75094309/10000000000) pt249.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (3461451529/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (7076532371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1766500613/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (360830101/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (67509753/500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (176913457/1250000000) := imul_nn (67509753/500000000) (176913457/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (55124167/400000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1443321609/10000000000) := imul_nn (55124167/400000000) (1443321609/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (733612261/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (446205209/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-703410771/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (801408829/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp176 rp177 h1 h2
  have hx26r : (92800363692438955371/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (185688695991509560333/4096000000000000000) := imul_nn (92800363692438955371/2048000000000000000) (185688695991509560333/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1394999/1048576) (1417929/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2747/2048) (11465/1048576) (by norm_num) hx26
  have hc26r : (1084089479/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1190629699/5000000000) := cos_encl2 _ (2747/2048) (isub (1084089479/5000000000) (1190629699/5000000000) (imul_nn (227465119/1000000000) (1137393583/5000000000) pt250.1 hd26.1 (by norm_num)) (imul_px (-13309029/1250000000) (13309029/1250000000) pt250.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4856188103/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9762702767/10000000000) := sin_encl2 _ (2747/2048) (iadd (4856188103/5000000000) (9762702767/10000000000) (imul_nn (9737248447/10000000000) (4868915263/5000000000) pt250.2 hd26.1 (by norm_num)) (imul_px (-24872241/10000000000) (24872241/10000000000) pt250.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (1084089479/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (1190629699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4856188103/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9762702767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (414527811/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (116750927/2500000000) := imul_nn (414527811/10000000000) (116750927/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (928440441/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1914624839/10000000000) := imul_nn (928440441/5000000000) (1914624839/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (669795371/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2464527899/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1153470111/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (679008417/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp252 rp253 h1 h2
  have hx27r : (11734415181796798309/256000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (187839630504236016397/4096000000000000000) := imul_nn (11734415181796798309/256000000000000000) (187839630504236016397/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (972689/524288) (984175/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (1911/1024) (5743/524288) (by norm_num) hx27
  have hc27r : (-377019903/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403198311/5000000000) := cos_encl2 _ (1911/1024) (isub (-377019903/1250000000) (-1403198311/5000000000) (imul_py (-363920657/1250000000) (-291119059/1000000000) pt251.1 hd27.1 (by norm_num)) (imul_px (-6549623/625000000) (6549623/625000000) pt251.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (2383587599/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9598705977/10000000000) := sin_encl2 _ (1911/1024) (iadd (2383587599/2500000000) (9598705977/10000000000) (imul_nn (956624121/1000000000) (9566815163/10000000000) pt251.2 hd27.1 (by norm_num)) (imul_nx (-15945407/5000000000) (15945407/5000000000) pt251.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-377019903/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1403198311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (2383587599/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (9598705977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-580460523/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-526361789/10000000000) := imul_px (-580460523/10000000000) (-526361789/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (178824251/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1847273129/10000000000) := imul_nn (178824251/1000000000) (1847273129/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (692129083/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (4402694009/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2941712621/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4563306797/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp255 rp256 h1 h2
  have hx28r : (47455590531646695307/1024000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23739041456058336909/512000000000000000) := imul_nn (47455590531646695307/1024000000000000000) (23739041456058336909/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1237869/524288) (1249427/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (2429/1024) (5779/524288) (by norm_num) hx28
  have hc28r : (-7259125201/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3552650267/5000000000) := cos_encl2 _ (2429/1024) (isub (-7259125201/10000000000) (-3552650267/5000000000) (imul_py (-7182431029/10000000000) (-3590997353/5000000000) pt254.1 hd28.1 (by norm_num)) (imul_px (-19173543/2500000000) (19173543/2500000000) pt254.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (687833091/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7037091261/10000000000) := sin_encl2 _ (2429/1024) (iadd (687833091/1000000000) (7037091261/10000000000) (imul_nn (6957499743/10000000000) (1739480607/2500000000) pt254.2 hd28.1 (by norm_num)) (imul_nx (-79168833/10000000000) (79168833/10000000000) pt254.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-7259125201/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3552650267/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (687833091/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (7037091261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1371846667/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1308269433/10000000000) := imul_px (-1371846667/10000000000) (-1308269433/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (1266478461/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (1329886167/10000000000) := imul_nn (1266478461/10000000000) (1329886167/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (279333933/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (3021899/9765625) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2104095541/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1473298241/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp258 rp259 h1 h2
  have hx29r : (11988835890684724253/256000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1535298329907763707/32768000000000000) := imul_nn (11988835890684724253/256000000000000000) (1535298329907763707/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (2987485/1048576) (3011107/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (2929/1024) (11811/1048576) (by norm_num) hx29
  have hc29r : (-9638379763/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-598452819/625000000) := cos_encl2 _ (2929/1024) (isub (-9638379763/10000000000) (-598452819/625000000) (imul_py (-4803558579/5000000000) (-9606507709/10000000000) pt257.1 hd29.1 (by norm_num)) (imul_px (-6252521/2000000000) (6252521/2000000000) pt257.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (666773189/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (288369503/1000000000) := sin_encl2 _ (2929/1024) (iadd (666773189/2500000000) (288369503/1000000000) (imul_nn (1387652929/5000000000) (346935241/1250000000) pt257.2 hd29.1 (by norm_num)) (imul_nx (-54106551/5000000000) (54106551/5000000000) pt257.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9638379763/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-598452819/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (666773189/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (288369503/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-357960691/2000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-69276443/400000000) := imul_px (-357960691/2000000000) (-69276443/400000000) hp29 hc29 (by norm_num)
  have hi29 : (482407231/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (535489103/10000000000) := imul_nn (482407231/10000000000) (535489103/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-39313379/1000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (1362513501/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4690598313/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (6428682067/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp261 rp262 h1 h2
  have hx30r : (96876305021856215947/2048000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (193844442373122607601/4096000000000000000) := imul_nn (96876305021856215947/2048000000000000000) (193844442373122607601/4096000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3481881/1048576) (3505895/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (853/256) (12007/1048576) (by norm_num) hx30
  have hc30r : (-9840888189/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-489844711/500000000) := cos_encl2 _ (853/256) (isub (-9840888189/10000000000) (-489844711/500000000) (imul_py (-9819213079/10000000000) (-981856933/1000000000) pt260.1 hd30.1 (by norm_num)) (imul_nx (-2167511/1000000000) (2167511/1000000000) pt260.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-2005333331/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1780334177/10000000000) := sin_encl2 _ (853/256) (iadd (-2005333331/10000000000) (-1780334177/10000000000) (imul_py (-473223951/2500000000) (-236596463/1250000000) pt260.2 hd30.1 (by norm_num)) (imul_nx (-112437527/10000000000) (112437527/10000000000) pt260.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9840888189/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-489844711/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-2005333331/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1780334177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-898346793/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-870878201/5000000000) := imul_px (-898346793/5000000000) (-870878201/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-366122393/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-15825977/500000000) := imul_px (-366122393/10000000000) (-15825977/500000000) hp30 hs30 (by norm_num)
  have hS30 : (-136864211/625000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-379242901/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (54055949/125000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (6112162527/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp264 rp265 h1 h2
  have hx31r : (97810257545323440117/2048000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (6116038523289791677/128000000000000000) := imul_nn (97810257545323440117/2048000000000000000) (6116038523289791677/128000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (3960065/1048576) (3984127/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (3879/1024) (12031/1048576) (by norm_num) hx31
  have hc31r : (-100639093/125000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7912369491/10000000000) := cos_encl2 _ (3879/1024) (isub (-100639093/125000000) (-7912369491/10000000000) (imul_py (-1995502791/2500000000) (-7981485767/10000000000) pt263.1 hd31.1 (by norm_num)) (imul_nx (-17279069/2500000000) (17279069/2500000000) pt263.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-3057746677/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1482982787/2500000000) := sin_encl2 _ (3879/1024) (iadd (-3057746677/5000000000) (-1482982787/2500000000) (imul_py (-3011955253/5000000000) (-1505878499/2500000000) pt263.2 hd31.1 (by norm_num)) (imul_nx (-715491/78125000) (715491/78125000) pt263.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-100639093/125000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7912369491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-3057746677/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1482982787/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1446026161/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1383483833/10000000000) := imul_px (-1446026161/10000000000) (-1383483833/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-54918789/500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-25930067/250000000) := imul_px (-54918789/500000000) (-25930067/250000000) hp31 hs31 (by norm_num)
  have hS31 : (-3635853537/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-881363367/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (161305007/500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (5074959847/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp267 rp268 h1 h2
  have hx32r : (98714555719417622257/2048000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (197522686308316248597/4096000000000000000) := imul_nn (98714555719417622257/2048000000000000000) (197522686308316248597/4096000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4422851/1048576) (4447037/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (4331/1024) (12093/1048576) (by norm_num) hx32
  have hc32r : (-949121451/2000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4541017443/10000000000) := cos_encl2 _ (4331/1024) (isub (-949121451/2000000000) (-4541017443/10000000000) (imul_py (-4643466751/10000000000) (-4643157947/10000000000) pt266.1 hd32.1 (by norm_num)) (imul_nx (-12767563/1250000000) (12767563/1250000000) pt266.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4455043671/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2200598541/2500000000) := sin_encl2 _ (4331/1024) (iadd (-4455043671/5000000000) (-2200598541/2500000000) (imul_py (-1771307049/2000000000) (-8855946261/10000000000) pt266.2 hd32.1 (by norm_num)) (imul_nx (-53552097/10000000000) (53552097/10000000000) pt266.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-949121451/2000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-4541017443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4455043671/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2200598541/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-83891339/1000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-390650903/5000000000) := imul_px (-83891339/1000000000) (-390650903/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-393774241/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1514490209/10000000000) := imul_px (-393774241/2500000000) (-1514490209/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-4474766927/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-127201427/500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (206375397/1250000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1780234819/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp270 rp271 h1 h2
  have hx33r : (24897756218305686989/512000000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (199276455450710559319/4096000000000000000) := imul_nn (24897756218305686989/512000000000000000) (199276455450710559319/4096000000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (2435909/524288) (2448059/524288) hx33r (by norm_num)
  have hd33 := dtrig _ (9539/2048) (6075/524288) (by norm_num) hx33
  have hc33r : (-662167303/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-430734041/10000000000) := cos_encl2 _ (9539/2048) (isub (-662167303/10000000000) (-430734041/10000000000) (imul_py (-109293803/2000000000) (-546432329/10000000000) pt269.1 hd33.1 (by norm_num)) (imul_nx (-7231143/625000000) (7231143/625000000) pt269.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-1248923679/1250000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4989027547/5000000000) := sin_encl2 _ (9539/2048) (iadd (-1248923679/1250000000) (-4989027547/5000000000) (imul_py (-9985057417/10000000000) (-9984387109/10000000000) pt269.2 hd33.1 (by norm_num)) (imul_nx (-1266403/2000000000) (1266403/2000000000) pt269.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (-662167303/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-430734041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-1248923679/1250000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4989027547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (-57634317/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-72960611/10000000000) := imul_px (-57634317/5000000000) (-72960611/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-86963959/500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-845074837/5000000000) := imul_px (-86963959/500000000) (-845074837/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-4590035561/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-2616989151/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-22069001/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (467579991/2500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (1288049347/10000000000) (2295017781/10000000000) hM hS33 (by norm_num)
  have e2 := imul_px (-1228299389/10000000000) (3253025687/1250000000) hT hI33 (by norm_num)
  have e3 := icmul (-1901932461/5000000000) (-2407700163/10000000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (-936028741/2500000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (12955761557/5000000000) := iadd (-936028741/2500000000) (12955761557/5000000000) (iadd (29874979/5000000000) (28319223277/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3991697643/625000000) (-36396338861/10000000000) hT hS33 (by norm_num)
  have f2 := imul_nx (-467579991/5000000000) (22069001/5000000000) hM hI33 (by norm_num)
  have f3 := icmul (-2869810647/500000000) (-27887469621/5000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (-1017045131/1250000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (21935034061/10000000000) := isub (-1017045131/1250000000) (21935034061/10000000000) (isub (-6391130029/1000000000) (-35461178879/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (359103/100000000) (57634317/10000000000) hM hr33 (by norm_num)
  have u2 := imul_px (-4840172769/2000000000) (-23506119709/10000000000) hT hi33 (by norm_num)
  have hY := iadd (-4832990709/2000000000) (-1465530337/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20048539/125000000) (-253678843/2500000000) hT hr33 (by norm_num)
  have v2 := imul_nx (415935271/5000000000) (86963959/1000000000) hM hi33 (by norm_num)
  have hYI := isub (-247352271/1000000000) (-923292957/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-969309177697/5000000000) (-7746825037/40000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2174110413/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (17662909/12500000) (2793273621/1250000000) hw hr33 (by norm_num)
  have g2 := imul_px (-189069249/5000000000) (0) hwi hi33 (by norm_num)
  have hZ := iadd (6876094351/5000000000) (2793273621/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-12530337/5000000000) (0) hwi hr33 (by norm_num)
  have g4 := imul_nx (32733234527/1000000000) (337179854351/10000000000) hw hi33 (by norm_num)
  have hZI := isub (-13488196601/400000000) (-32733234527/1000000000) g3 g4 (by norm_num)
  have hPR2 : (8014855481/10000000000) ≤ PRe2 33 σ t ∧ PRe2 33 σ t ≤ (19025214829/5000000000) := PRe2_encl 33 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1612919131/2000000000) ≤ PIm2 33 σ t ∧ PIm2 33 σ t ≤ (4469039717/2000000000) := PIm2_encl 33 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8014855481/10000000000)^2 ≤ PRe2 33 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 33 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 33 σ t (1/2) (65/128) (56993/4096) (2920541/16777216) (8014855481/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp273 rp274 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt272.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt272.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt272.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt272.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6900836863/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-85937851/125000000) := imul_px (-6900836863/10000000000) (-85937851/125000000) hp2 hc2 (by norm_num)
  have hi2 : (-1573954477/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-6008361/39062500) := imul_px (-1573954477/10000000000) (-6008361/39062500) hp2 hs2 (by norm_num)
  have hS2 : (3099163137/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (39062149/125000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1573954477/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-6008361/39062500) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp276 rp277 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt275.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt275.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt275.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt275.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5285114813/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5245318129/10000000000) := imul_px (-5285114813/10000000000) (-5245318129/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2314113897/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2362810149/10000000000) := imul_nn (2314113897/10000000000) (2362810149/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-546487919/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2120346209/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (37007971/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (824669733/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp279 rp280 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt278.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt278.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt278.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt278.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4480270871/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1131079311/2500000000) := imul_nn (4480270871/10000000000) (1131079311/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (132319751/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1084974771/5000000000) := imul_nn (132319751/625000000) (1084974771/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (458863839/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (480794207/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (714318859/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (119784771/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp282 rp283 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt281.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt281.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt281.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt281.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4114374247/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4069240679/10000000000) := imul_px (-4114374247/10000000000) (-4069240679/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-89886687/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-348370479/2000000000) := imul_px (-89886687/500000000) (-348370479/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-455013763/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-416317411/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16555339/156250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7829793/62500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp285 rp286 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt284.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt284.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt284.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt284.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1985898561/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (250575933/625000000) := imul_nn (1985898561/5000000000) (250575933/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-818003421/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-382488973/5000000000) := imul_px (-818003421/10000000000) (-382488973/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (215174207/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (585986321/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9661531/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (243894467/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp288 rp289 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt287.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt287.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt287.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt287.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-88800779/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-682494921/5000000000) := imul_px (-88800779/625000000) (-682494921/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (54311209/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (704116451/2000000000) := imul_nn (54311209/156250000) (704116451/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (365464803/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (489477721/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3717455651/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4008371189/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp291 rp292 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt290.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt290.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt290.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt290.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-698467287/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1370720703/5000000000) := imul_px (-698467287/2500000000) (-1370720703/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1102455579/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2149188717/10000000000) := imul_px (-1102455579/5000000000) (-2149188717/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1031469771/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-440621491/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1512544493/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (232397809/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp294 rp295 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt293.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt293.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt293.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt293.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2197828421/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (450627481/2000000000) := imul_nn (2197828421/10000000000) (450627481/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-622362427/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1217789587/5000000000) := imul_px (-622362427/2500000000) (-1217789587/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (134888879/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (490651441/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-195381043/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-288198351/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp297 rp298 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt296.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt296.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt296.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt296.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1258612323/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2568986959/10000000000) := imul_nn (1258612323/5000000000) (2568986959/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1827587713/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1883818749/10000000000) := imul_nn (1827587713/10000000000) (1883818749/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (106084541/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (956137/3125000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (425341249/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1307422047/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp300 rp301 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt299.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt299.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt299.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt299.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1157901223/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-68955453/625000000) := imul_px (-1157901223/10000000000) (-68955453/625000000) hp11 hc11 (by norm_num)
  have hi11 : (2757972521/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (560397833/2000000000) := imul_nn (2757972521/10000000000) (560397833/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (747106151/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (122271947/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3608655019/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1027352803/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp303 rp304 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt302.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt302.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt302.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt302.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2886376661/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2857151529/10000000000) := imul_px (-2886376661/10000000000) (-2857151529/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-99924049/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-51832631/10000000000) := imul_px (-99924049/10000000000) (-51832631/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1392164359/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-900800377/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (350873097/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4057578581/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp306 rp307 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt305.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt305.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt305.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt305.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-589222429/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-70212589/625000000) := imul_px (-589222429/5000000000) (-70212589/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-316356623/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-621420343/2500000000) := imul_px (-316356623/1250000000) (-621420343/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2570609217/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2024201801/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (488938993/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1571897209/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp309 rp310 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt308.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt308.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt308.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt308.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (738406121/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (382691033/2500000000) := imul_nn (738406121/5000000000) (382691033/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1108695963/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2168374029/10000000000) := imul_px (-1108695963/5000000000) (-2168374029/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-43751879/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-493437669/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-61975697/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-29823841/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp312 rp313 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt311.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt311.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt311.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt311.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (510872583/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (645524403/2500000000) := imul_nn (510872583/2000000000) (645524403/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-6094293/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-97791/625000000) := imul_px (-6094293/1250000000) (-97791/625000000) hp15 hs15 (by norm_num)
  have hS15 : (73028297/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2088659943/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-322067071/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-149510369/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp315 rp316 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt314.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt314.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt314.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt314.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (385374719/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (796933459/5000000000) := imul_nn (385374719/2500000000) (796933459/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (381067139/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (244376367/1250000000) := imul_nn (381067139/2000000000) (244376367/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (187629051/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3682526861/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (617067411/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (67848473/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp318 rp319 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt317.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt317.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt317.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt317.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-412676427/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-363847529/10000000000) := imul_px (-412676427/10000000000) (-363847529/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (236368653/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (479479441/2000000000) := imul_nn (236368653/1000000000) (479479441/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2589388389/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (829669833/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2980753941/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (750873333/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp321 rp322 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt320.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt320.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt320.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt320.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-48497987/250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-946090577/5000000000) := imul_px (-48497987/250000000) (-946090577/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (82740929/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1376084893/10000000000) := imul_nn (82740929/625000000) (1376084893/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (649468909/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (713249089/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (860921761/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2565225779/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp324 rp325 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt323.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt323.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt323.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt323.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1137629953/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-224294649/1000000000) := imul_px (-1137629953/5000000000) (-224294649/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-339538081/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-145674803/5000000000) := imul_px (-339538081/10000000000) (-145674803/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1625790997/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-102056039/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (991267681/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (9451371/19531250) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp327 rp328 h1 h2
  have hx20r : (170735769466608921657/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (8540832711904982837/204800000000000000) := imul_nn (170735769466608921657/4096000000000000000) (8540832711904982837/204800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (130551/32768) (131209/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (2045/512) (329/32768) (by norm_num) hx20
  have hc20r : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6504736681/10000000000) := cos_encl2 _ (2045/512) (isub (-3328133461/5000000000) (-6504736681/10000000000) (imul_py (-6580667647/10000000000) (-1645083989/2500000000) pt326.1 hd20.1 (by norm_num)) (imul_nx (-3023971/400000000) (3023971/400000000) pt326.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373157227/500000000) := sin_encl2 _ (2045/512) (iadd (-1519133519/2000000000) (-373157227/500000000) (imul_py (-1882398957/2500000000) (-7529216307/10000000000) pt326.2 hd20.1 (by norm_num)) (imul_nx (-66071767/10000000000) (66071767/10000000000) pt326.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6504736681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-373157227/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-744193753/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1437581027/10000000000) := imul_px (-744193753/5000000000) (-1437581027/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-84922201/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-824697103/5000000000) := imul_px (-84922201/500000000) (-824697103/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3114178503/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2254029339/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (141664169/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1594853873/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp330 rp331 h1 h2
  have hx21r : (173516467293117359633/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (54249584187200227/1280000000000000) := imul_nn (173516467293117359633/4096000000000000000) (54249584187200227/1280000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1222455/262144) (1227721/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9571/2048) (2633/262144) (by norm_num) hx21
  have hc21r : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29000803/1000000000) := cos_encl2 _ (9571/2048) (isub (-245378273/5000000000) (-29000803/1000000000) (imul_py (-78078427/2000000000) (-390372441/10000000000) pt329.1 hd21.1 (by norm_num)) (imul_nx (-100364411/10000000000) (100364411/10000000000) pt329.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987951621/10000000000) := sin_encl2 _ (9571/2048) (iadd (-9996297931/10000000000) (-9987951621/10000000000) (imul_py (-4996188397/5000000000) (-4995936379/5000000000) pt329.2 hd21.1 (by norm_num)) (imul_nx (-3921137/10000000000) (3921137/10000000000) pt329.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-29000803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9987951621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-53545963/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-62536729/10000000000) := imul_px (-53545963/5000000000) (-62536729/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-545343107/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-430756227/2000000000) := imul_px (-545343107/2500000000) (-430756227/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3221270429/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-579141517/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (21313569/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1035926611/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp333 rp334 h1 h2
  have hx22r : (176167782544196759389/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (8812562034527116263/204800000000000000) := imul_nn (176167782544196759389/4096000000000000000) (8812562034527116263/204800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1392141/262144) (1397491/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (10897/2048) (2675/262144) (by norm_num) hx22
  have hc22r : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5799381943/10000000000) := cos_encl2 _ (10897/2048) (isub (2815809977/5000000000) (5799381943/10000000000) (imul_nn (2857676079/5000000000) (5715649739/10000000000) pt332.1 hd22.1 (by norm_num)) (imul_nx (-20933051/2500000000) (20933051/2500000000) pt332.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4073408303/5000000000) := sin_encl2 _ (10897/2048) (iadd (-4131946203/5000000000) (-4073408303/5000000000) (imul_py (-4102784057/5000000000) (-4102570449/5000000000) pt332.2 hd22.1 (by norm_num)) (imul_px (-14581073/2500000000) (14581073/2500000000) pt332.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5799381943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4073408303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1186254571/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (61821663/500000000) := imul_nn (1186254571/10000000000) (61821663/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-440467257/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-13728481/80000000) := imul_px (-440467257/2500000000) (-13728481/80000000) hp22 hs22 (by norm_num)
  have hS22 : (-1017507929/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-135016601/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-52394211/312500000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-340066757/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp336 rp337 h1 h2
  have hx23r : (89350610924198122279/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (8939294009616563997/204800000000000000) := imul_nn (89350610924198122279/2048000000000000000) (8939294009616563997/204800000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1554281/262144) (1559703/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (3041/512) (2711/262144) (by norm_num) hx23
  have hc23r : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4724943181/5000000000) := cos_encl2 _ (3041/512) (isub (9379679529/10000000000) (4724943181/5000000000) (imul_nn (9414531211/10000000000) (235375867/250000000) pt335.1 hd23.1 (by norm_num)) (imul_nx (-17425841/5000000000) (17425841/5000000000) pt335.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3272485783/10000000000) := sin_encl2 _ (3041/512) (iadd (-866849969/2500000000) (-3272485783/10000000000) (imul_py (-421254117/1250000000) (-3369852723/10000000000) pt335.2 hd23.1 (by norm_num)) (imul_px (-4868347/500000000) (4868347/500000000) pt335.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4724943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3272485783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1931988399/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1970439003/10000000000) := imul_nn (1931988399/10000000000) (1970439003/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-723003399/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-674053367/10000000000) := imul_px (-723003399/10000000000) (-674053367/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-103027459/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (178061239/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2399618151/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1354186881/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (-222576549/5000000000) (5151373/1000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-33404840569/10000000000) (-1884257151/1000000000) hT hI23 (by norm_num)
  have e3 := icmul (44435733177/10000000000) (45320097069/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1058573951/1000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (26529039289/10000000000) := iadd (1058573951/1000000000) (26529039289/10000000000) (iadd (-33849993667/10000000000) (-939552889/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-717117397/5000000000) (12393862119/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (671803647/10000000000) (299952269/2500000000) hM hI23 (by norm_num)
  have f3 := icmul (-16629078177/10000000000) (-15503227441/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (12869183571/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (28351136649/10000000000) := isub (12869183571/10000000000) (28351136649/10000000000) (isub (-263404387/1000000000) (1465257309/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-492609751/5000000000) (-958447369/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-1258107111/1250000000) (-234474631/250000000) hT hi23 (by norm_num)
  have hY := iadd (-1105007639/1000000000) (-10337432609/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (26882279009/10000000000) (27430281239/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (167196831/5000000000) (3615017/100000000) hM hi23 (by norm_num)
  have hYI := isub (26520777309/10000000000) (27095887577/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-970216832161/5000000000) (-1938559761643/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1087570191/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-95587654373/2500000000) (-187263748513/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-15726339/2000000000) (0) hwi hi23 (by norm_num)
  have hZ := iadd (-382429249187/10000000000) (-187263748513/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (214299073/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (65334636723/5000000000) (35073503371/2500000000) hw hi23 (by norm_num)
  have hZI := isub (-35073503371/2500000000) (-130454974373/10000000000) g3 g4 (by norm_num)
  have hPR2 : (449026331/312500000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (153485469/50000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-593535931/5000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (2923617009/2000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (449026331/312500000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 23 σ t (1/2) (129/256) (14255/1024) (1749147/8388608) (449026331/312500000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp338 rp339 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt272.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt272.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt272.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt272.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-688217719/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6856438337/10000000000) := imul_px (-688217719/1000000000) (-6856438337/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-392424637/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1533981359/10000000000) := imul_px (-392424637/2500000000) (-1533981359/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (311782281/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3143561663/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-392424637/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1533981359/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp340 rp341 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt275.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt275.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt275.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt275.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-657810281/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5222856719/10000000000) := imul_px (-657810281/1250000000) (-5222856719/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2304204439/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1176345917/5000000000) := imul_nn (2304204439/10000000000) (1176345917/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1072329719/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-129955941/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (734505891/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (32748419/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp342 rp343 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt278.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt278.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt278.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt278.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4456075169/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4499883501/10000000000) := imul_nn (4456075169/10000000000) (4499883501/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (526420633/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2158230649/10000000000) := imul_nn (526420633/2500000000) (2158230649/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2311415731/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (484117689/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2840188423/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (744235281/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp344 rp345 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt281.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt281.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt281.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt281.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4088588539/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4043738523/10000000000) := imul_px (-4088588539/10000000000) (-4043738523/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1786466939/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-173093611/1000000000) := imul_px (-1786466939/10000000000) (-173093611/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-222146601/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-811575039/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (263430371/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (623002507/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp346 rp347 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt284.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt284.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt284.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt284.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3944095259/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1990626109/5000000000) := imul_nn (3944095259/10000000000) (1990626109/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-406149083/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-759642499/10000000000) := imul_px (-406149083/5000000000) (-759642499/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2166922451/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (117905107/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (120711659/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (97272503/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp348 rp349 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt287.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt287.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt287.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt287.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1410053517/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1354653681/10000000000) := imul_px (-1410053517/10000000000) (-1354653681/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (689919313/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (349392303/1000000000) := imul_nn (689919313/2000000000) (349392303/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (378434467/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1003448459/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3691019883/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (796057109/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp350 rp351 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt290.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt290.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt290.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt290.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1385633609/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-271926303/1000000000) := imul_px (-1385633609/5000000000) (-271926303/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2187073799/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-213180169/1000000000) := imul_px (-2187073799/10000000000) (-213180169/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-503599571/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1715814571/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (375986521/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (369696771/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp352 rp353 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt293.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt293.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt293.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt293.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2179045473/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2233881577/10000000000) := imul_nn (2179045473/10000000000) (2233881577/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-24681743/100000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3863623/16000000) := imul_px (-24681743/100000000) (-3863623/16000000) hp9 hs9 (by norm_num)
  have hS9 : (164647189/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (259033503/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-120528527/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-14157013/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp354 rp355 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt296.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt296.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt296.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt296.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2494684633/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2545984137/10000000000) := imul_nn (2494684633/10000000000) (2545984137/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1811222923/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1866950953/10000000000) := imul_nn (1811222923/10000000000) (1866950953/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1329665911/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3064051143/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (846994707/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1300670433/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp356 rp357 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt299.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt299.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt299.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt299.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-183537/1600000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1093001057/10000000000) := imul_px (-183537/1600000) (-1093001057/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (683064833/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1387933279/5000000000) := imul_nn (683064833/2500000000) (1387933279/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (378056393/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (985525043/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3579254039/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4076536991/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp358 rp359 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt302.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt302.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt302.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt302.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2858494861/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1414776027/5000000000) := imul_px (-2858494861/10000000000) (-1414776027/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-24739701/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-51331939/10000000000) := imul_px (-24739701/2500000000) (-51331939/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1346269289/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-53656373/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (696059047/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1006301263/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp360 rp361 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt305.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt305.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt305.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt305.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-145837067/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1112201967/10000000000) := imul_px (-145837067/1250000000) (-1112201967/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2505622041/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2460901021/10000000000) := imul_px (-2505622041/10000000000) (-2460901021/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-100518633/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-394140787/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (487336597/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1564304031/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp362 rp363 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt308.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt308.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt308.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt308.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1461666127/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (757532461/5000000000) := imul_nn (1461666127/10000000000) (757532461/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2194650799/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-214613529/1000000000) := imul_px (-2194650799/10000000000) (-214613529/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-525649849/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-455639013/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-243995521/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-581831259/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp364 rp365 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt311.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt311.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt311.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt311.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (101099369/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1277463747/5000000000) := imul_nn (101099369/400000000) (1277463747/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-24120663/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-48381/312500000) := imul_px (-24120663/5000000000) (-48381/312500000) hp15 hs15 (by norm_num)
  have hS15 : (1476184527/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2099288481/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1268218931/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-583379451/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp366 rp367 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt314.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt314.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt314.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt314.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (762446801/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (394174547/2500000000) := imul_nn (762446801/5000000000) (394174547/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (235601389/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (966976027/5000000000) := imul_nn (235601389/1250000000) (966976027/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (3001078129/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3675986669/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (616592181/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1350572603/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp368 rp369 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt317.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt317.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt317.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt317.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-408134433/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-179921479/5000000000) := imul_px (-408134433/10000000000) (-179921479/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2337671373/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2371011003/10000000000) := imul_nn (2337671373/10000000000) (2371011003/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (162058981/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3316143711/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1477131777/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1860791803/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp370 rp371 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt320.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt320.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt320.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt320.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1918140193/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-935468793/5000000000) := imul_px (-1918140193/10000000000) (-935468793/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1308991911/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (680317861/5000000000) := imul_nn (1308991911/10000000000) (680317861/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (674803503/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (11561649/80000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (852651093/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (79409677/156250000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp372 rp373 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt323.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt323.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt323.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt323.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2249240451/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-6929051/31250000) := imul_px (-2249240451/10000000000) (-6929051/31250000) hp19 hc19 (by norm_num)
  have hi19 : (-167827593/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-144008877/5000000000) := imul_px (-167827593/5000000000) (-144008877/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-393609237/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-154418039/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3927600279/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2397100787/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp374 rp375 h1 h2
  have hx20r : (170735769466608921657/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (8540832711904982837/204800000000000000) := imul_nn (170735769466608921657/4096000000000000000) (8540832711904982837/204800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (130551/32768) (131209/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (2045/512) (329/32768) (by norm_num) hx20
  have hc20r : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6504736681/10000000000) := cos_encl2 _ (2045/512) (isub (-3328133461/5000000000) (-6504736681/10000000000) (imul_py (-6580667647/10000000000) (-1645083989/2500000000) pt326.1 hd20.1 (by norm_num)) (imul_nx (-3023971/400000000) (3023971/400000000) pt326.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373157227/500000000) := sin_encl2 _ (2045/512) (iadd (-1519133519/2000000000) (-373157227/500000000) (imul_py (-1882398957/2500000000) (-7529216307/10000000000) pt326.2 hd20.1 (by norm_num)) (imul_nx (-66071767/10000000000) (66071767/10000000000) pt326.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6504736681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-373157227/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-183883999/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-88803517/625000000) := imul_px (-183883999/1250000000) (-88803517/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-1678684763/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-815102613/5000000000) := imul_px (-1678684763/10000000000) (-815102613/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-152275447/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2192946467/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (562228879/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (790999087/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp376 rp377 h1 h2
  have hx21r : (173516467293117359633/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (54249584187200227/1280000000000000) := imul_nn (173516467293117359633/4096000000000000000) (54249584187200227/1280000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1222455/262144) (1227721/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9571/2048) (2633/262144) (by norm_num) hx21
  have hc21r : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29000803/1000000000) := cos_encl2 _ (9571/2048) (isub (-245378273/5000000000) (-29000803/1000000000) (imul_py (-78078427/2000000000) (-390372441/10000000000) pt329.1 hd21.1 (by norm_num)) (imul_nx (-100364411/10000000000) (100364411/10000000000) pt329.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987951621/10000000000) := sin_encl2 _ (9571/2048) (iadd (-9996297931/10000000000) (-9987951621/10000000000) (imul_py (-4996188397/5000000000) (-4995936379/5000000000) pt329.2 hd21.1 (by norm_num)) (imul_nx (-3921137/10000000000) (3921137/10000000000) pt329.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-29000803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9987951621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-105825869/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-15449349/2500000000) := imul_px (-105825869/10000000000) (-15449349/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-269447987/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-532079587/2500000000) := imul_px (-269447987/1250000000) (-532079587/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-3151334809/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2254743863/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (4666581/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (517839/5000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp378 rp379 h1 h2
  have hx22r : (176167782544196759389/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (8812562034527116263/204800000000000000) := imul_nn (176167782544196759389/4096000000000000000) (8812562034527116263/204800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1392141/262144) (1397491/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (10897/2048) (2675/262144) (by norm_num) hx22
  have hc22r : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5799381943/10000000000) := cos_encl2 _ (10897/2048) (isub (2815809977/5000000000) (5799381943/10000000000) (imul_nn (2857676079/5000000000) (5715649739/10000000000) pt332.1 hd22.1 (by norm_num)) (imul_nx (-20933051/2500000000) (20933051/2500000000) pt332.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4073408303/5000000000) := sin_encl2 _ (10897/2048) (iadd (-4131946203/5000000000) (-4073408303/5000000000) (imul_py (-4102784057/5000000000) (-4102570449/5000000000) pt332.2 hd22.1 (by norm_num)) (imul_px (-14581073/2500000000) (14581073/2500000000) pt332.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5799381943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4073408303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (586008717/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (305398497/2500000000) := imul_nn (586008717/5000000000) (305398497/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-870361823/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1695464391/10000000000) := imul_px (-870361823/5000000000) (-1695464391/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-15834539/80000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-8265199/80000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-823696013/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-659786391/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (254251727/5000000000) (49096349/500000000) hM hS22 (by norm_num)
  have e2 := imul_px (-22933177081/10000000000) (-9180470161/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (6446095887/2500000000) (3359383467/1250000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (3359709921/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (3735304911/2000000000) := iadd (3359709921/10000000000) (3735304911/2000000000) (iadd (-22424673627/10000000000) (-8198543181/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-27553876153/10000000000) (-7187782083/5000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (162369307/5000000000) (102157611/1250000000) hM hI22 (by norm_num)
  have f3 := icmul (-9573980053/2500000000) (-18650108301/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (8929079561/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (2949452179/1250000000) := isub (8929079561/10000000000) (2949452179/1250000000) (isub (-28371137041/10000000000) (-735015139/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-606025143/10000000000) (-57685233/1000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-6058109271/2500000000) (-11795605717/5000000000) hT hi22 (by norm_num)
  have hY := iadd (-24838462227/10000000000) (-6042015941/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4076952491/2500000000) (17005685839/10000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (834486379/10000000000) (431781061/5000000000) hM hi22 (by norm_num)
  have hYI := isub (7722123921/5000000000) (808559973/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940433359147/10000000000) (-1938559456467/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (543527603/5000000000) (2175140381/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-47408434513/2000000000) (-113601273991/5000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-37863183/1000000000) (-184306339/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-47484160879/2000000000) (-227386854321/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (25480953/2000000000) (132856921/5000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (328675852827/10000000000) (42221977897/1250000000) hw hi22 (by norm_num)
  have hZI := isub (-337648418411/10000000000) (-65682027797/2000000000) g3 g4 (by norm_num)
  have hPR2 : (7272210287/5000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (30234441827/10000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-435491451/10000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (228586183/156250000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7272210287/5000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 22 σ t (129/256) (65/128) (14255/1024) (883497/4194304) (7272210287/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp178 rp179 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt226.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt226.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt226.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt226.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-274820327/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3412959863/5000000000) := imul_px (-274820327/400000000) (-3412959863/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-76825331/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1494490671/10000000000) := imul_px (-76825331/500000000) (-1494490671/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (125179673/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1587040137/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-76825331/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1494490671/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp180 rp181 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt227.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt227.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt227.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt227.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5223124029/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1032175523/2000000000) := imul_px (-5223124029/10000000000) (-1032175523/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (464415227/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (595308821/2500000000) := imul_nn (464415227/2000000000) (595308821/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-523408051/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1986797341/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (157113903/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (886744613/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp182 rp183 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt228.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt228.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt228.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt228.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (110682349/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4495214627/10000000000) := imul_nn (110682349/250000000) (4495214627/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1020609033/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1052883439/5000000000) := imul_nn (1020609033/5000000000) (1052883439/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (583415439/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1254208643/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2826787581/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2992511491/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp184 rp185 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt229.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt229.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt229.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt229.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-408056893/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4010908673/10000000000) := imul_px (-408056893/1000000000) (-4010908673/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1733876761/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-833958677/5000000000) := imul_px (-1733876761/10000000000) (-833958677/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-873453587/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1502491387/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (54645541/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1324594137/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp186 rp187 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt230.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt230.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt230.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt230.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (775934041/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3944322807/10000000000) := imul_nn (775934041/2000000000) (3944322807/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-852853309/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-198664997/2500000000) := imul_px (-852853309/10000000000) (-198664997/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2132763031/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (122091571/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (240057511/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (529934149/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp188 rp189 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt231.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt231.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt231.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt231.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-677963657/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-645150957/5000000000) := imul_px (-677963657/5000000000) (-645150957/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (853649507/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3484559573/10000000000) := imul_nn (853649507/2500000000) (3484559573/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (776835717/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (575764753/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3654655539/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2007246861/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp190 rp191 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt232.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt232.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt232.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt232.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2777810761/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-54085997/200000000) := imul_px (-2777810761/10000000000) (-54085997/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-2132097873/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-32190351/156250000) := imul_px (-2132097873/10000000000) (-32190351/156250000) hp8 hs8 (by norm_num)
  have hS8 : (-500243761/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-194096293/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (761278833/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (977155629/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp192 rp193 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt233.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt233.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt233.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt233.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (42147023/200000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1090356657/5000000000) := imul_nn (42147023/200000000) (1090356657/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2477988037/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2403960553/10000000000) := imul_px (-2477988037/10000000000) (-2403960553/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (53188053/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (62794297/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-955430371/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-89929859/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp194 rp195 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt234.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt234.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt234.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt234.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (619377133/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2550238139/10000000000) := imul_nn (619377133/2500000000) (2550238139/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1741324391/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2831491/15625000) := imul_nn (1741324391/10000000000) (2831491/15625000) hp10 hs10 (by norm_num)
  have hS10 : (1291942319/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3178181109/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (39294701/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (272500989/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp196 rp197 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt235.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt235.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt235.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt235.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1094081407/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1029924987/10000000000) := imul_px (-1094081407/10000000000) (-1029924987/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (168653433/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (276692309/1000000000) := imul_nn (168653433/625000000) (276692309/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1489803231/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1074128061/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (871087237/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (825885607/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp198 rp199 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt236.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt236.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt236.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt236.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-141567349/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-694082609/2500000000) := imul_px (-141567349/500000000) (-694082609/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-2643753/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-64193/125000000) := imul_px (-2643753/500000000) (-64193/125000000) hp12 hs12 (by norm_num)
  have hS12 : (-1341543749/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-314037157/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (107233559/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (824858519/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp200 rp201 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt237.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt237.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt237.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt237.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1196506329/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-282991497/2500000000) := imul_px (-1196506329/10000000000) (-282991497/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1230529671/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2392593297/10000000000) := imul_px (-1230529671/5000000000) (-2392593297/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1269025039/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-880020151/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (485207273/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (865849649/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp202 rp203 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt238.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt238.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt238.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt238.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (139404343/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (292349473/2000000000) := imul_nn (139404343/1000000000) (292349473/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-549404249/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-265964771/1250000000) := imul_px (-549404249/2500000000) (-265964771/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-143000831/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-298292937/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-24544049/200000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-39601887/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp204 rp205 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt239.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt239.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt239.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt239.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2473381533/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2527615749/10000000000) := imul_nn (2473381533/10000000000) (2527615749/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-91812167/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-45354539/10000000000) := imul_px (-91812167/10000000000) (-45354539/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (265874977/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (557330703/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1319014617/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-441373409/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp206 rp207 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt240.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt240.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt240.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt240.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (381357051/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (796940861/5000000000) := imul_nn (381357051/2500000000) (796940861/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (908120687/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1885570679/10000000000) := imul_nn (908120687/5000000000) (1885570679/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2854803089/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1911602267/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (497226757/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (144419727/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp208 rp209 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161473328117846927223/4096000000000000000) := imul_nn (20174603919681606577/512000000000000000) (161473328117846927223/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28235/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (1755/1024) (155/16384) (by norm_num) hx17
  have hc17r : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333032741/2500000000) := cos_encl2 _ (1755/1024) (isub (-759735287/5000000000) (-333032741/2500000000) (imul_py (-1425832673/10000000000) (-285153773/2000000000) pt241.1 hd17.1 (by norm_num)) (imul_px (-93637901/10000000000) (93637901/10000000000) pt241.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911317123/10000000000) := sin_encl2 _ (1755/1024) (iadd (9883896157/10000000000) (9911317123/10000000000) (imul_nn (395895407/400000000) (1979565621/2000000000) pt241.2 hd17.1 (by norm_num)) (imul_nx (-6744509/5000000000) (6744509/5000000000) pt241.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-333032741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9911317123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-72091697/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-77274531/2500000000) := imul_px (-72091697/2000000000) (-77274531/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (45867769/200000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1175612877/5000000000) := imul_nn (45867769/200000000) (1175612877/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (623586151/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (351410641/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2790615207/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (237213939/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp210 rp211 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8236547879891357029/204800000000000000) := imul_nn (10290807347516208149/256000000000000000) (8236547879891357029/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310281/524288) (1320375/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2569/1024) (5047/524288) (by norm_num) hx18
  have hc18r : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80064213/100000000) := cos_encl2 _ (2569/1024) (isub (-4060328677/5000000000) (-80064213/100000000) (imul_py (-8063726139/10000000000) (-1612670503/2000000000) pt242.1 hd18.1 (by norm_num)) (imul_px (-11386243/2000000000) (11386243/2000000000) pt242.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1198340549/2000000000) := sin_encl2 _ (2569/1024) (iadd (5836179601/10000000000) (1198340549/2000000000) (imul_nn (2956902081/5000000000) (739259773/1250000000) pt242.2 hd18.1 (by norm_num)) (imul_nx (-77624561/10000000000) (77624561/10000000000) pt242.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-80064213/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1198340549/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-233915193/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-901899793/5000000000) := imul_px (-233915193/1250000000) (-901899793/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1314856907/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1380725961/10000000000) := imul_nn (1314856907/10000000000) (1380725961/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (31151153/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (213788353/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2052736057/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1035229797/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp212 rp213 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20976551342460497581/512000000000000000) := imul_nn (83866455443570908017/2048000000000000000) (20976551342460497581/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (852309/262144) (857515/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6679/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916178513/10000000000) := cos_encl2 _ (6679/2048) (isub (-9940370593/10000000000) (-9916178513/10000000000) (imul_py (-9928519287/10000000000) (-9928029819/10000000000) pt243.1 hd19.1 (by norm_num)) (imul_nx (-5925653/5000000000) (5925653/5000000000) pt243.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1094880561/10000000000) := sin_encl2 _ (6679/2048) (iadd (-161514123/1250000000) (-1094880561/10000000000) (imul_py (-1193526193/10000000000) (-149183419/1250000000) pt243.2 hd19.1 (by norm_num)) (imul_nx (-98586791/10000000000) (98586791/10000000000) pt243.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9916178513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1094880561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2228618747/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2172634697/10000000000) := imul_px (-2228618747/10000000000) (-2172634697/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-289690127/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-239888329/10000000000) := imul_px (-289690127/10000000000) (-239888329/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1605595687/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-462327873/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3815781987/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (308516291/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp214 rp215 h1 h2
  have hx20r : (85327442347611494667/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170735769466713674791/4096000000000000000) := imul_nn (85327442347611494667/2048000000000000000) (170735769466713674791/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2078631/524288) (2089049/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (2035/512) (5209/524288) (by norm_num) hx20
  have hc20r : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6652615379/10000000000) := cos_encl2 _ (2035/512) (isub (-6799983813/10000000000) (-6652615379/10000000000) (imul_py (-840808199/1250000000) (-8407667/12500000) pt244.1 hd20.1 (by norm_num)) (imul_nx (-73518221/10000000000) (73518221/10000000000) pt244.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7332444021/10000000000) := sin_encl2 _ (2035/512) (iadd (-746646921/1000000000) (-7332444021/10000000000) (imul_py (-924954903/1250000000) (-7399274007/10000000000) pt244.2 hd20.1 (by norm_num)) (imul_nx (-33414993/5000000000) (33414993/5000000000) pt244.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6652615379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7332444021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-74267517/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1419542861/10000000000) := imul_px (-74267517/500000000) (-1419542861/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1630933673/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1564605493/10000000000) := imul_px (-1630933673/10000000000) (-1564605493/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3090946027/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-940935367/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1092424157/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3371655163/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp216 rp217 h1 h2
  have hx21r : (86717132593649426323/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1084477920582638561/25600000000000000) := imul_nn (86717132593649426323/2048000000000000000) (1084477920582638561/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4868783/1048576) (4889937/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4765/1024) (10577/1048576) (by norm_num) hx21
  have hc21r : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244809499/5000000000) := cos_encl2 _ (4765/1024) (isub (-138207491/2000000000) (-244809499/5000000000) (imul_py (-147585811/2500000000) (-590313209/10000000000) pt245.1 hd21.1 (by norm_num)) (imul_nx (-100694211/10000000000) (100694211/10000000000) pt245.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9976096881/10000000000) := sin_encl2 _ (4765/1024) (iadd (-312141073/312500000) (-9976096881/10000000000) (imul_py (-1996511907/2000000000) (-4991025841/5000000000) pt245.2 hd21.1 (by norm_num)) (imul_nx (-5954801/10000000000) (5954801/10000000000) pt245.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-244809499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9976096881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-147252391/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-50939959/5000000000) := imul_px (-147252391/10000000000) (-50939959/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1064220617/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2027174/9765625) := imul_px (-1064220617/5000000000) (-2027174/9765625) hp21 hs21 (by norm_num)
  have hS21 : (-1619099209/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-495937663/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1410177/250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1295828987/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp218 rp219 h1 h2
  have hx22r : (88042162198978055159/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176167782544301626509/4096000000000000000) := imul_nn (88042162198978055159/2048000000000000000) (176167782544301626509/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5546943/1048576) (5568577/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10855/2048) (10817/1048576) (by norm_num) hx22
  have hc22r : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2816010243/5000000000) := cos_encl2 _ (10855/2048) (isub (5460047223/10000000000) (2816010243/5000000000) (imul_nn (5545886301/10000000000) (173318169/312500000) pt246.1 hd22.1 (by norm_num)) (imul_nx (-42919539/5000000000) (42919539/5000000000) pt246.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263393341/10000000000) := sin_encl2 _ (10855/2048) (iadd (-2094565937/2500000000) (-8263393341/10000000000) (imul_py (-4160524961/5000000000) (-8320607167/10000000000) pt246.2 hd22.1 (by norm_num)) (imul_px (-28606913/5000000000) (28606913/5000000000) pt246.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (2816010243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8263393341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1109198689/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1172102469/10000000000) := imul_nn (1109198689/10000000000) (1172102469/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1743634217/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1678693369/10000000000) := imul_px (-1743634217/10000000000) (-1678693369/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2128999729/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-811648183/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1687227137/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-191432191/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp220 rp221 h1 h2
  have hx23r : (44654140876141545749/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178701221848501168671/4096000000000000000) := imul_nn (44654140876141545749/1024000000000000000) (178701221848501168671/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6195451/1048576) (6217477/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6061/1024) (11013/1048576) (by norm_num) hx23
  have hc23r : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381362899/10000000000) := cos_encl2 _ (6061/1024) (isub (4653008617/5000000000) (9381362899/10000000000) (imul_nn (1868686477/2000000000) (2335986937/2500000000) pt247.1 hd23.1 (by norm_num)) (imul_nx (-37415151/10000000000) (37415151/10000000000) pt247.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-866014571/2500000000) := sin_encl2 _ (6061/1024) (iadd (-1830265141/5000000000) (-866014571/2500000000) (imul_py (-142495701/400000000) (-3562196041/10000000000) pt247.2 hd23.1 (by norm_num)) (imul_px (-98137757/10000000000) (98137757/10000000000) pt247.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9381362899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-866014571/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (923831221/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1908815207/10000000000) := imul_nn (923831221/5000000000) (1908815207/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-744803921/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-687771173/10000000000) := imul_px (-744803921/10000000000) (-687771173/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-281337287/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (68572939/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1216015529/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-214127111/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp222 rp223 h1 h2
  have hx24r : (90520507249773629483/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181126821953071609099/4096000000000000000) := imul_nn (90520507249773629483/2048000000000000000) (181126821953071609099/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (227489/1048576) (249695/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (233/1024) (11103/1048576) (by norm_num) hx24
  have hc24r : (1943562551/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2441532697/2500000000) := cos_encl2 _ (233/1024) (isub (1943562551/2000000000) (2441532697/2500000000) (imul_nn (9741698697/10000000000) (4871122423/5000000000) pt248.1 hd24.1 (by norm_num)) (imul_px (-11942971/5000000000) (11942971/5000000000) pt248.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (16816589/78125000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358964217/10000000000) := sin_encl2 _ (233/1024) (iadd (16816589/78125000) (2358964217/10000000000) (imul_nn (1127840287/5000000000) (451161407/2000000000) pt248.2 hd24.1 (by norm_num)) (imul_px (-51578591/5000000000) (51578591/5000000000) pt248.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1943562551/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (2441532697/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (16816589/78125000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2358964217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1887542517/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1944618429/10000000000) := imul_nn (1887542517/10000000000) (1944618429/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (5226201/125000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (234856843/5000000000) := imul_nn (5226201/125000000) (234856843/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (160620523/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3041785453/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1006967489/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-600921869/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp224 rp225 h1 h2
  have hx25r : (11460405014961756581/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (183453389886764559307/4096000000000000000) := imul_nn (11460405014961756581/256000000000000000) (183453389886764559307/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (822799/1048576) (845297/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1629/2048) (11249/1048576) (by norm_num) hx25
  have hc25r : (3461451529/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7076532371/10000000000) := cos_encl2 _ (1629/2048) (isub (3461451529/5000000000) (7076532371/10000000000) (imul_nn (6999516313/10000000000) (1749979779/2500000000) pt249.1 hd25.1 (by norm_num)) (imul_px (-15322651/2000000000) (15322651/2000000000) pt249.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1766500613/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (360830101/500000000) := sin_encl2 _ (1629/2048) (iadd (1766500613/2500000000) (360830101/500000000) (imul_nn (7141096761/10000000000) (7141507711/10000000000) pt249.2 hd25.1 (by norm_num)) (imul_px (-75094309/10000000000) (75094309/10000000000) pt249.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (3461451529/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (7076532371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1766500613/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (360830101/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (5143221/39062500) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1380159967/10000000000) := imul_nn (5143221/39062500) (1380159967/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1343880601/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1407478223/10000000000) := imul_nn (1343880601/10000000000) (1407478223/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1461434903/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (221097271/500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-670054377/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (403278177/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp380 rp381 h1 h2
  have hx26r : (92800363692438955371/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (185688695991509560333/4096000000000000000) := imul_nn (92800363692438955371/2048000000000000000) (185688695991509560333/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1394999/1048576) (1417929/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2747/2048) (11465/1048576) (by norm_num) hx26
  have hc26r : (1084089479/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1190629699/5000000000) := cos_encl2 _ (2747/2048) (isub (1084089479/5000000000) (1190629699/5000000000) (imul_nn (227465119/1000000000) (1137393583/5000000000) pt250.1 hd26.1 (by norm_num)) (imul_px (-13309029/1250000000) (13309029/1250000000) pt250.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4856188103/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9762702767/10000000000) := sin_encl2 _ (2747/2048) (iadd (4856188103/5000000000) (9762702767/10000000000) (imul_nn (9737248447/10000000000) (4868915263/5000000000) pt250.2 hd26.1 (by norm_num)) (imul_px (-24872241/10000000000) (24872241/10000000000) pt250.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (1084089479/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (1190629699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4856188103/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9762702767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (404109521/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (1821067/40000000) := imul_nn (404109521/10000000000) (1821067/40000000) hp26 hc26 (by norm_num)
  have hi26 : (90510603/500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1866505581/10000000000) := imul_nn (90510603/500000000) (1866505581/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3326979327/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (487721217/1000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1140157683/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (534612387/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp382 rp383 h1 h2
  have hx27r : (11734415181796798309/256000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (187839630504236016397/4096000000000000000) := imul_nn (11734415181796798309/256000000000000000) (187839630504236016397/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (972689/524288) (984175/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (1911/1024) (5743/524288) (by norm_num) hx27
  have hc27r : (-377019903/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403198311/5000000000) := cos_encl2 _ (1911/1024) (isub (-377019903/1250000000) (-1403198311/5000000000) (imul_py (-363920657/1250000000) (-291119059/1000000000) pt251.1 hd27.1 (by norm_num)) (imul_px (-6549623/625000000) (6549623/625000000) pt251.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (2383587599/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9598705977/10000000000) := sin_encl2 _ (1911/1024) (iadd (2383587599/2500000000) (9598705977/10000000000) (imul_nn (956624121/1000000000) (9566815163/10000000000) pt251.2 hd27.1 (by norm_num)) (imul_nx (-15945407/5000000000) (15945407/5000000000) pt251.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-377019903/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1403198311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (2383587599/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (9598705977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-565705317/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-6412269/125000000) := imul_px (-565705317/10000000000) (-6412269/125000000) hp27 hc27 (by norm_num)
  have hi27 : (1742784867/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (225039471/1250000000) := imul_nn (1742784867/10000000000) (225039471/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (276127401/1000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (87284613/200000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (57658851/200000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4473377703/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp384 rp385 h1 h2
  have hx28r : (47455590531646695307/1024000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23739041456058336909/512000000000000000) := imul_nn (47455590531646695307/1024000000000000000) (23739041456058336909/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1237869/524288) (1249427/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (2429/1024) (5779/524288) (by norm_num) hx28
  have hc28r : (-7259125201/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3552650267/5000000000) := cos_encl2 _ (2429/1024) (isub (-7259125201/10000000000) (-3552650267/5000000000) (imul_py (-7182431029/10000000000) (-3590997353/5000000000) pt254.1 hd28.1 (by norm_num)) (imul_px (-19173543/2500000000) (19173543/2500000000) pt254.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (687833091/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7037091261/10000000000) := sin_encl2 _ (2429/1024) (iadd (687833091/1000000000) (7037091261/10000000000) (imul_nn (6957499743/10000000000) (1739480607/2500000000) pt254.2 hd28.1 (by norm_num)) (imul_nx (-79168833/10000000000) (79168833/10000000000) pt254.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-7259125201/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3552650267/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (687833091/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (7037091261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-668297347/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-159331359/1250000000) := imul_px (-668297347/5000000000) (-159331359/1250000000) hp28 hc28 (by norm_num)
  have hi28 : (1233933801/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (647856221/5000000000) := imul_nn (1233933801/10000000000) (647856221/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (356169829/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1544789889/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4116876351/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1153818029/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp386 rp387 h1 h2
  have hx29r : (11988835890684724253/256000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1535298329907763707/32768000000000000) := imul_nn (11988835890684724253/256000000000000000) (1535298329907763707/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (2987485/1048576) (3011107/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (2929/1024) (11811/1048576) (by norm_num) hx29
  have hc29r : (-9638379763/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-598452819/625000000) := cos_encl2 _ (2929/1024) (isub (-9638379763/10000000000) (-598452819/625000000) (imul_py (-4803558579/5000000000) (-9606507709/10000000000) pt257.1 hd29.1 (by norm_num)) (imul_px (-6252521/2000000000) (6252521/2000000000) pt257.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (666773189/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (288369503/1000000000) := sin_encl2 _ (2929/1024) (iadd (666773189/2500000000) (288369503/1000000000) (imul_nn (1387652929/5000000000) (346935241/1250000000) pt257.2 hd29.1 (by norm_num)) (imul_nx (-54106551/5000000000) (54106551/5000000000) pt257.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9638379763/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-598452819/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (666773189/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (288369503/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-348666671/2000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1686943331/10000000000) := imul_px (-348666671/2000000000) (-1686943331/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (469881897/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (52158577/1000000000) := imul_nn (469881897/10000000000) (52158577/1000000000) hp29 hs29 (by norm_num)
  have hS29 : (-318654039/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (1402636447/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (573344781/1250000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1258135183/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-690360127/10000000000) (31367507/2000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (6379132577/1000000000) (87530393659/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-10111333459/2000000000) (-48921356599/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (3136074587/2500000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (7753174919/2000000000) := iadd (3136074587/2500000000) (7753174919/2000000000) (iadd (63100965643/10000000000) (43843615597/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4433850011/10000000000) (19516713629/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-774048013/2500000000) (-1110855513/5000000000) hM hI29 (by norm_num)
  have f3 := icmul (13626575013/10000000000) (1512598733/1000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-3467625263/2000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (2246582667/2500000000) := isub (-3467625263/2000000000) (2246582667/2500000000) (isub (-442427797/2000000000) (22612905681/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (32684527/400000000) (429023443/5000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (6534983433/10000000000) (907188043/1250000000) hT hi29 (by norm_num)
  have hY := iadd (229753019/312500000) (811555123/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24257274879/10000000000) (-4692305361/2000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-256717997/10000000000) (-227599043/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-6007418959/2500000000) (-2900601101/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1938617134691/10000000000) (-968352519273/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (543270111/2500000000) (2174110413/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (40838895611/1250000000) (337965591349/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (25527279/2500000000) (226797011/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (81703318501/2500000000) (8454809709/250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-758039841/10000000000) (-91646589/2500000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-50557755547/5000000000) (-1421910371/156250000) hw hi29 (by norm_num)
  have hZI := isub (90244223903/10000000000) (50374462369/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1178205167/1250000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (36061643499/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-5476399429/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (21290676991/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1178205167/1250000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (65/128) (33/64) (56993/4096) (758641/4194304) (1178205167/1250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

end RB2_H_c36
end EM

#print axioms EM.RB2_H_c36.tile0
#print axioms EM.RB2_H_c36.tile1
#print axioms EM.RB2_H_c36.tile2
#print axioms EM.RB2_H_c36.tile3
#print axioms EM.RB2_H_c36.tile4
#print axioms EM.RB2_H_c36.tile5
#print axioms EM.RB2_H_c36.tile6
#print axioms EM.RB2_H_c36.tile7
#print axioms EM.RB2_H_c36.tile8
#print axioms EM.RB2_H_c36.tile9
