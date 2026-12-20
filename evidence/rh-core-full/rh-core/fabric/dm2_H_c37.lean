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
namespace RB2_H_c37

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

theorem pt0 : ((-9754200783/10000000000) ≤ Real.cos (6889/2048) ∧ Real.cos (6889/2048) ≤ (-4877100391/5000000000)) ∧ ((-2203535137/10000000000) ≤ Real.sin (6889/2048) ∧ Real.sin (6889/2048) ≤ (-68860473/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9139189357/10000000000) ≤ Real.cos (2789/1024) ∧ Real.cos (2789/1024) ≤ (-2284797339/2500000000)) ∧ ((507370949/1250000000) ≤ Real.sin (2789/1024) ∧ Real.sin (2789/1024) ≤ (4058967593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2257240793/2500000000) ≤ Real.cos (455/1024) ∧ Real.cos (455/1024) ≤ (9028963173/10000000000)) ∧ ((859716791/2000000000) ≤ Real.sin (455/1024) ∧ Real.sin (455/1024) ≤ (1074645989/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1835664113/2000000000) ≤ Real.cos (3635/1024) ∧ Real.cos (3635/1024) ≤ (-2294580141/2500000000)) ∧ ((-992422277/2500000000) ≤ Real.sin (3635/1024) ∧ Real.sin (3635/1024) ≤ (-3969689107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9808956567/10000000000) ≤ Real.cos (12467/2048) ∧ Real.cos (12467/2048) ≤ (1226119571/1250000000)) ∧ ((-972673/5000000) ≤ Real.sin (12467/2048) ∧ Real.sin (12467/2048) ≤ (-1945345999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1849543297/5000000000) ≤ Real.cos (3993/2048) ∧ Real.cos (3993/2048) ≤ (-3699086593/10000000000)) ∧ ((1858136253/2000000000) ≤ Real.sin (3993/2048) ∧ Real.sin (3993/2048) ≤ (4645340633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7859823887/10000000000) ≤ Real.cos (7799/2048) ∧ Real.cos (7799/2048) ≤ (-3929911943/5000000000)) ∧ ((-6182488859/10000000000) ≤ Real.sin (7799/2048) ∧ Real.sin (7799/2048) ≤ (-3091244429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((6704956417/10000000000) ≤ Real.cos (2789/512) ∧ Real.cos (2789/512) ≤ (3352478209/5000000000)) ∧ ((-7419134683/10000000000) ≤ Real.sin (2789/512) ∧ Real.sin (2789/512) ≤ (-3709567341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8078088247/10000000000) ≤ Real.cos (1291/2048) ∧ Real.cos (1291/2048) ≤ (1009761031/1250000000)) ∧ ((5894445713/10000000000) ≤ Real.sin (1291/2048) ∧ Real.sin (1291/2048) ≤ (2947222857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-3013627/8000000) ≤ Real.cos (501/256) ∧ Real.cos (501/256) ≤ (-3767033749/10000000000)) ∧ ((9263339393/10000000000) ≤ Real.sin (501/256) ∧ Real.sin (501/256) ≤ (4631669697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-999652171/1000000000) ≤ Real.cos (811/256) ∧ Real.cos (811/256) ≤ (-9996521709/10000000000)) ∧ ((-263730383/10000000000) ≤ Real.sin (811/256) ∧ Real.sin (811/256) ≤ (-131865191/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4170184293/10000000000) ≤ Real.cos (4385/1024) ∧ Real.cos (4385/1024) ≤ (-1042546073/2500000000)) ∧ ((-1817796061/2000000000) ≤ Real.sin (4385/1024) ∧ Real.sin (4385/1024) ≤ (-568061269/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1131079519/2000000000) ≤ Real.cos (5441/1024) ∧ Real.cos (5441/1024) ≤ (1413849399/2500000000)) ∧ ((-8247210319/10000000000) ≤ Real.sin (5441/1024) ∧ Real.sin (5441/1024) ≤ (-4123605159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1999904981/2000000000) ≤ Real.cos (803/128) ∧ Real.cos (803/128) ≤ (4999762453/5000000000)) ∧ ((-97476529/10000000000) ≤ Real.sin (803/128) ∧ Real.sin (803/128) ≤ (-6092283/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1260887039/2000000000) ≤ Real.cos (455/512) ∧ Real.cos (455/512) ≤ (1576108799/2500000000)) ∧ ((1552470249/2000000000) ≤ Real.sin (455/512) ∧ Real.sin (455/512) ≤ (3881175623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-160922781/1000000000) ≤ Real.cos (887/512) ∧ Real.cos (887/512) ≤ (-1609227809/10000000000)) ∧ ((9869669997/10000000000) ≤ Real.sin (887/512) ∧ Real.sin (887/512) ≤ (4934834999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-817487889/1000000000) ≤ Real.cos (5177/2048) ∧ Real.cos (5177/2048) ≤ (-8174878889/10000000000)) ∧ ((2879728943/5000000000) ≤ Real.sin (5177/2048) ∧ Real.sin (5177/2048) ≤ (5759457887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9903992221/10000000000) ≤ Real.cos (3359/1024) ∧ Real.cos (3359/1024) ≤ (-495199611/500000000)) ∧ ((-10799741/78125000) ≤ Real.sin (3359/1024) ∧ Real.sin (3359/1024) ≤ (-1382366847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-6580667647/10000000000) ≤ Real.cos (2045/512) ∧ Real.cos (2045/512) ≤ (-3290333823/5000000000)) ∧ ((-1882398957/2500000000) ≤ Real.sin (2045/512) ∧ Real.sin (2045/512) ≤ (-7529595827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-78078427/2000000000) ≤ Real.cos (9571/2048) ∧ Real.cos (9571/2048) ≤ (-195196067/5000000000)) ∧ ((-4996188397/5000000000) ≤ Real.sin (9571/2048) ∧ Real.sin (9571/2048) ≤ (-9992376793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((2857824869/5000000000) ≤ Real.cos (10897/2048) ∧ Real.cos (10897/2048) ≤ (5715649739/10000000000)) ∧ ((-4102784057/5000000000) ≤ Real.sin (10897/2048) ∧ Real.sin (10897/2048) ≤ (-8205568113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-9783414687/10000000000) ≤ Real.cos (6861/2048) ∧ Real.cos (6861/2048) ≤ (-4891707343/5000000000)) ∧ ((-2069975139/10000000000) ≤ Real.sin (6861/2048) ∧ Real.sin (6861/2048) ≤ (-1034987569/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-4524941269/5000000000) ≤ Real.cos (2767/1024) ∧ Real.cos (2767/1024) ≤ (-9049882537/10000000000)) ∧ ((531795691/1250000000) ≤ Real.sin (2767/1024) ∧ Real.sin (2767/1024) ≤ (4254365529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((9143112751/10000000000) ≤ Real.cos (427/1024) ∧ Real.cos (427/1024) ≤ (571444547/625000000)) ∧ ((4050122123/10000000000) ≤ Real.sin (427/1024) ∧ Real.sin (427/1024) ≤ (1012530531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((486725923/500000000) ≤ Real.cos (12395/2048) ∧ Real.cos (12395/2048) ≤ (9734518461/10000000000)) ∧ ((-457783807/2000000000) ≤ Real.sin (12395/2048) ∧ Real.sin (12395/2048) ≤ (-1144459517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-417255371/1250000000) ≤ Real.cos (1957/1024) ∧ Real.cos (1957/1024) ≤ (-3338042967/10000000000)) ∧ ((1885284797/2000000000) ≤ Real.sin (1957/1024) ∧ Real.sin (1957/1024) ≤ (4713211993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-8106721147/10000000000) ≤ Real.cos (7715/2048) ∧ Real.cos (7715/2048) ≤ (-4053360573/5000000000)) ∧ ((-1171000807/2000000000) ≤ Real.sin (7715/2048) ∧ Real.sin (7715/2048) ≤ (-2927502017/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((1275262823/2000000000) ≤ Real.cos (11067/2048) ∧ Real.cos (11067/2048) ≤ (1594078529/2500000000)) ∧ ((-1540683203/2000000000) ≤ Real.sin (11067/2048) ∧ Real.sin (11067/2048) ≤ (-3851708007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((1667467311/2000000000) ≤ Real.cos (599/1024) ∧ Real.cos (599/1024) ≤ (2084334139/2500000000)) ∧ ((110433363/200000000) ≤ Real.sin (599/1024) ∧ Real.sin (599/1024) ≤ (5521668151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-3324231153/10000000000) ≤ Real.cos (3911/2048) ∧ Real.cos (3911/2048) ≤ (-207764447/625000000)) ∧ ((9431303581/10000000000) ≤ Real.sin (3911/2048) ∧ Real.sin (3911/2048) ≤ (4715651791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-9997368827/10000000000) ≤ Real.cos (6387/2048) ∧ Real.cos (6387/2048) ≤ (-4998684413/5000000000)) ∧ ((114691489/5000000000) ≤ Real.sin (6387/2048) ∧ Real.sin (6387/2048) ≤ (229382979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((1304248047/2500000000) ≤ Real.cos (10775/2048) ∧ Real.cos (10775/2048) ≤ (5216992189/10000000000)) ∧ ((-8531294891/10000000000) ≤ Real.sin (10775/2048) ∧ Real.sin (10775/2048) ≤ (-853129489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((1679825539/2500000000) ≤ Real.cos (427/512) ∧ Real.cos (427/512) ≤ (6719302157/10000000000)) ∧ ((3703072323/5000000000) ≤ Real.sin (427/512) ∧ Real.sin (427/512) ≤ (7406144647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-526388777/5000000000) ≤ Real.cos (3433/2048) ∧ Real.cos (3433/2048) ≤ (-1052777553/10000000000)) ∧ ((9944428561/10000000000) ≤ Real.sin (3433/2048) ∧ Real.sin (3433/2048) ≤ (4972214281/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-7832689711/10000000000) ≤ Real.cos (1265/512) ∧ Real.cos (1265/512) ≤ (-783268971/1000000000)) ∧ ((621682973/1000000000) ≤ Real.sin (1265/512) ∧ Real.sin (1265/512) ≤ (6216829731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 67 128 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 66 128 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-9967555653/10000000000) ≤ Real.cos (6599/2048) ∧ Real.cos (6599/2048) ≤ (-2491888913/2500000000)) ∧ ((-804881559/10000000000) ≤ Real.sin (6599/2048) ∧ Real.sin (6599/2048) ≤ (-402440779/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 67 128 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 66 128 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 67 128 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 66 128 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-989455651/10000000000) ≤ Real.cos (1181/256) ∧ Real.cos (1181/256) ≤ (-19789113/200000000)) ∧ ((-2487732119/2500000000) ≤ Real.sin (1181/256) ∧ Real.sin (1181/256) ≤ (-398037139/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 67 128 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 66 128 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((5204489581/10000000000) ≤ Real.cos (2693/512) ∧ Real.cos (2693/512) ≤ (2602244791/5000000000)) ∧ ((-4269463907/5000000000) ≤ Real.sin (2693/512) ∧ Real.sin (2693/512) ≤ (-8538927813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 67 128 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 66 128 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((9188090319/10000000000) ≤ Real.cos (12037/2048) ∧ Real.cos (12037/2048) ≤ (114851129/125000000)) ∧ ((-157880949/400000000) ≤ Real.sin (12037/2048) ∧ Real.sin (12037/2048) ≤ (-986755931/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 67 128 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 66 128 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-4887111839/5000000000) ≤ Real.cos (3435/1024) ∧ Real.cos (3435/1024) ≤ (-9774223677/10000000000)) ∧ ((-1056474267/5000000000) ≤ Real.sin (3435/1024) ∧ Real.sin (3435/1024) ≤ (-2112948533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((1138143181/1250000000) ≤ Real.cos (873/2048) ∧ Real.cos (873/2048) ≤ (9105145449/10000000000)) ∧ ((4134770413/10000000000) ≤ Real.sin (873/2048) ∧ Real.sin (873/2048) ≤ (2067385207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-4629819707/5000000000) ≤ Real.cos (7227/2048) ∧ Real.cos (7227/2048) ≤ (-9259639413/10000000000)) ∧ ((-3776119429/10000000000) ≤ Real.sin (7227/2048) ∧ Real.sin (7227/2048) ≤ (-944029857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((9760672707/10000000000) ≤ Real.cos (12419/2048) ∧ Real.cos (12419/2048) ≤ (2440168177/2500000000)) ∧ ((-543672023/2500000000) ≤ Real.sin (12419/2048) ∧ Real.sin (12419/2048) ≤ (-2174688091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((-1605183423/2000000000) ≤ Real.cos (7743/2048) ∧ Real.cos (7743/2048) ≤ (-4012958557/5000000000)) ∧ ((-298264373/500000000) ≤ Real.sin (7743/2048) ∧ Real.sin (7743/2048) ≤ (-5965287459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((1622117249/2500000000) ≤ Real.cos (11097/2048) ∧ Real.cos (11097/2048) ≤ (6488468997/10000000000)) ∧ ((-1521837969/2000000000) ≤ Real.sin (11097/2048) ∧ Real.sin (11097/2048) ≤ (-1902297461/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((8252804701/10000000000) ≤ Real.cos (1229/2048) ∧ Real.cos (1229/2048) ≤ (4126402351/5000000000)) ∧ ((2823615349/5000000000) ≤ Real.sin (1229/2048) ∧ Real.sin (1229/2048) ≤ (5647230699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((-1735591747/5000000000) ≤ Real.cos (3943/2048) ∧ Real.cos (3943/2048) ≤ (-3471183493/10000000000)) ∧ ((2344553331/2500000000) ≤ Real.sin (3943/2048) ∧ Real.sin (3943/2048) ≤ (375128533/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((-9999799103/10000000000) ≤ Real.cos (6421/2048) ∧ Real.cos (6421/2048) ≤ (-4999899551/5000000000)) ∧ ((7923381/1250000000) ≤ Real.sin (6421/2048) ∧ Real.sin (6421/2048) ≤ (63387049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-4478346641/10000000000) ≤ Real.cos (2175/512) ∧ Real.cos (2175/512) ≤ (-55979333/125000000)) ∧ ((-8941163871/10000000000) ≤ Real.sin (2175/512) ∧ Real.sin (2175/512) ≤ (-894116387/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((4994849723/5000000000) ≤ Real.cos (12775/2048) ∧ Real.cos (12775/2048) ≤ (9989699447/10000000000)) ∧ ((-453767519/10000000000) ≤ Real.sin (12775/2048) ∧ Real.sin (12775/2048) ≤ (-226883759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((6584410473/10000000000) ≤ Real.cos (1745/2048) ∧ Real.cos (1745/2048) ≤ (3292205237/5000000000)) ∧ ((3763161527/5000000000) ≤ Real.sin (1745/2048) ∧ Real.sin (1745/2048) ≤ (1505264611/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-124194667/1000000000) ≤ Real.cos (217/128) ∧ Real.cos (217/128) ≤ (-1241946669/10000000000)) ∧ ((62016117/62500000) ≤ Real.sin (217/128) ∧ Real.sin (217/128) ≤ (9922578721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-7949649291/10000000000) ≤ Real.cos (5099/2048) ∧ Real.cos (5099/2048) ≤ (-794964929/1000000000)) ∧ ((3033276947/5000000000) ≤ Real.sin (5099/2048) ∧ Real.sin (5099/2048) ≤ (1213310779/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((-9949935209/10000000000) ≤ Real.cos (6639/2048) ∧ Real.cos (6639/2048) ≤ (-1243741901/1250000000)) ∧ ((-999394489/10000000000) ≤ Real.sin (6639/2048) ∧ Real.sin (6639/2048) ≤ (-124924311/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((-6873245129/10000000000) ≤ Real.cos (8099/2048) ∧ Real.cos (8099/2048) ≤ (-859155641/1250000000)) ∧ ((-7263504761/10000000000) ≤ Real.sin (8099/2048) ∧ Real.sin (8099/2048) ≤ (-181587619/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((-790057763/10000000000) ≤ Real.cos (9489/2048) ∧ Real.cos (9489/2048) ≤ (-395028881/5000000000)) ∧ ((-9968741583/10000000000) ≤ Real.sin (9489/2048) ∧ Real.sin (9489/2048) ≤ (-4984370791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((336156103/625000000) ≤ Real.cos (5407/1024) ∧ Real.cos (5407/1024) ≤ (5378497649/10000000000)) ∧ ((-8430407051/10000000000) ≤ Real.sin (5407/1024) ∧ Real.sin (5407/1024) ≤ (-168608141/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((1158387177/1250000000) ≤ Real.cos (12079/2048) ∧ Real.cos (12079/2048) ≤ (9267097417/10000000000)) ∧ ((-3757779327/10000000000) ≤ Real.sin (12079/2048) ∧ Real.sin (12079/2048) ≤ (-1878889663/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((4893728607/5000000000) ≤ Real.cos (423/2048) ∧ Real.cos (423/2048) ≤ (1957491443/2000000000)) ∧ ((1025387887/5000000000) ≤ Real.sin (423/2048) ∧ Real.sin (423/2048) ≤ (82031031/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp194 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 67 128 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 66 128 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 68 128 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 67 128 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 68 128 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 67 128 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 68 128 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((20:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1748567/8388608) :=
  rpow_hi 20 (by norm_num) (67/128) 67 128 (1748567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (17/32) 68 128 (1664411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((21:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3408953/16777216) :=
  rpow_hi 21 (by norm_num) (67/128) 67 128 (3408953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (17/32) 68 128 (1623781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((22:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3326947/16777216) :=
  rpow_hi 22 (by norm_num) (67/128) 67 128 (3326947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 23 (by norm_num) (17/32) 68 128 (1585885/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((23:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1625215/8388608) :=
  rpow_hi 23 (by norm_num) (67/128) 67 128 (1625215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt240 : ((-976379007/1000000000) ≤ Real.cos (215/64) ∧ Real.cos (215/64) ≤ (-9763790069/10000000000)) ∧ ((-1080324429/5000000000) ≤ Real.sin (215/64) ∧ Real.sin (215/64) ≤ (-2160648857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-364368629/400000000) ≤ Real.cos (5563/2048) ∧ Real.cos (5563/2048) ≤ (-2277303931/2500000000)) ∧ ((2062897773/5000000000) ≤ Real.sin (5563/2048) ∧ Real.sin (5563/2048) ≤ (4125795547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((9068453487/10000000000) ≤ Real.cos (891/2048) ∧ Real.cos (891/2048) ≤ (566778343/625000000)) ∧ ((33717083/80000000) ≤ Real.sin (891/2048) ∧ Real.sin (891/2048) ≤ (263414711/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-115231777/125000000) ≤ Real.cos (7249/2048) ∧ Real.cos (7249/2048) ≤ (-9218542159/10000000000)) ∧ ((-3875368429/10000000000) ≤ Real.sin (7249/2048) ∧ Real.sin (7249/2048) ≤ (-968842107/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((1957097309/2000000000) ≤ Real.cos (12443/2048) ∧ Real.cos (12443/2048) ≤ (4892743273/5000000000)) ∧ ((-257519813/1250000000) ≤ Real.sin (12443/2048) ∧ Real.sin (12443/2048) ≤ (-2060158503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-3580843571/10000000000) ≤ Real.cos (3967/2048) ∧ Real.cos (3967/2048) ≤ (-358084357/1000000000)) ∧ ((466844619/500000000) ≤ Real.sin (3967/2048) ∧ Real.sin (3967/2048) ≤ (9336892381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-79436129/100000000) ≤ Real.cos (7771/2048) ∧ Real.cos (7771/2048) ≤ (-7943612899/10000000000)) ∧ ((-607445587/1000000000) ≤ Real.sin (7771/2048) ∧ Real.sin (7771/2048) ≤ (-6074455869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((6599231627/10000000000) ≤ Real.cos (11127/2048) ∧ Real.cos (11127/2048) ≤ (1649807907/2500000000)) ∧ ((-1878332737/2500000000) ≤ Real.sin (11127/2048) ∧ Real.sin (11127/2048) ≤ (-7513330947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((4083190999/5000000000) ≤ Real.cos (315/512) ∧ Real.cos (315/512) ≤ (8166381999/10000000000)) ∧ ((5771499377/10000000000) ≤ Real.sin (315/512) ∧ Real.sin (315/512) ≤ (2885749689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-14147813/39062500) ≤ Real.cos (497/256) ∧ Real.cos (497/256) ≤ (-3621840127/10000000000)) ∧ ((1864213229/2000000000) ≤ Real.sin (497/256) ∧ Real.sin (497/256) ≤ (4660533073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-4999736689/5000000000) ≤ Real.cos (6455/2048) ∧ Real.cos (6455/2048) ≤ (-9999473377/10000000000)) ∧ ((-102626351/10000000000) ≤ Real.sin (6455/2048) ∧ Real.sin (6455/2048) ≤ (-2052527/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-2162448511/5000000000) ≤ Real.cos (8735/2048) ∧ Real.cos (8735/2048) ≤ (-4324897021/10000000000)) ∧ ((-2254097183/2500000000) ≤ Real.sin (8735/2048) ∧ Real.sin (8735/2048) ≤ (-9016388731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((5509560857/10000000000) ≤ Real.cos (5423/1024) ∧ Real.cos (5423/1024) ≤ (2754780429/5000000000)) ∧ ((-2086335591/2500000000) ≤ Real.sin (5423/1024) ∧ Real.sin (5423/1024) ≤ (-8345342363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((9996266699/10000000000) ≤ Real.cos (3203/512) ∧ Real.cos (3203/512) ≤ (99962667/100000000)) ∧ ((-68306329/2500000000) ≤ Real.sin (3203/512) ∧ Real.sin (3203/512) ≤ (-54645063/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((6443636517/10000000000) ≤ Real.cos (1783/2048) ∧ Real.cos (1783/2048) ≤ (3221818259/5000000000)) ∧ ((59743689/78125000) ≤ Real.sin (1783/2048) ∧ Real.sin (1783/2048) ≤ (7647192193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-1425832673/10000000000) ≤ Real.cos (1755/1024) ∧ Real.cos (1755/1024) ≤ (-44557271/312500000)) ∧ ((1237228513/1250000000) ≤ Real.sin (1755/1024) ∧ Real.sin (1755/1024) ≤ (1979565621/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-8063726139/10000000000) ≤ Real.cos (2569/1024) ∧ Real.cos (2569/1024) ≤ (-4031863069/5000000000)) ∧ ((5914078183/10000000000) ≤ Real.sin (2569/1024) ∧ Real.sin (2569/1024) ≤ (739259773/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-9928519287/10000000000) ≤ Real.cos (6679/2048) ∧ Real.cos (6679/2048) ≤ (-4964259643/5000000000)) ∧ ((-1193526193/10000000000) ≤ Real.sin (6679/2048) ∧ Real.sin (6679/2048) ≤ (-74595387/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-840808199/1250000000) ≤ Real.cos (2035/512) ∧ Real.cos (2035/512) ≤ (-6726465591/10000000000)) ∧ ((-924954903/1250000000) ≤ Real.sin (2035/512) ∧ Real.sin (2035/512) ≤ (-7399639223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-147585811/2500000000) ≤ Real.cos (4765/1024) ∧ Real.cos (4765/1024) ≤ (-590343243/10000000000)) ∧ ((-1996511907/2000000000) ≤ Real.sin (4765/1024) ∧ Real.sin (4765/1024) ≤ (-4991279767/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((5546181407/10000000000) ≤ Real.cos (10855/2048) ∧ Real.cos (10855/2048) ≤ (173318169/312500000)) ∧ ((-4160524961/5000000000) ≤ Real.sin (10855/2048) ∧ Real.sin (10855/2048) ≤ (-8321049921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((9343947747/10000000000) ≤ Real.cos (6061/1024) ∧ Real.cos (6061/1024) ≤ (2335986937/2500000000)) ∧ ((-142495701/400000000) ≤ Real.sin (6061/1024) ∧ Real.sin (6061/1024) ≤ (-890598131/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((1948448969/2000000000) ≤ Real.cos (233/1024) ∧ Real.cos (233/1024) ≤ (4871122423/5000000000)) ∧ ((1127903517/5000000000) ≤ Real.sin (233/1024) ∧ Real.sin (233/1024) ≤ (451161407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((1399983823/2000000000) ≤ Real.cos (1629/2048) ∧ Real.cos (1629/2048) ≤ (1749979779/2500000000)) ∧ ((714150771/1000000000) ≤ Real.sin (1629/2048) ∧ Real.sin (1629/2048) ≤ (7141507711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp264 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (67/128) 67 128 (3111611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 66 128 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt266 : ((454957433/2000000000) ≤ Real.cos (2747/2048) ∧ Real.cos (2747/2048) ≤ (1137393583/5000000000)) ∧ ((389513221/400000000) ≤ Real.sin (2747/2048) ∧ Real.sin (2747/2048) ≤ (4868915263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp267 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (67/128) 67 128 (1524191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 66 128 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt269 : ((9415034679/10000000000) ≤ Real.cos (3041/512) ∧ Real.cos (3041/512) ≤ (235375867/250000000)) ∧ ((-421254117/1250000000) ≤ Real.sin (3041/512) ∧ Real.sin (3041/512) ≤ (-674006587/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((9692737901/10000000000) ≤ Real.cos (509/2048) ∧ Real.cos (509/2048) ≤ (4846368951/5000000000)) ∧ ((245984389/1000000000) ≤ Real.sin (509/2048) ∧ Real.sin (509/2048) ≤ (2459843891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((1368976929/2000000000) ≤ Real.cos (1673/2048) ∧ Real.cos (1673/2048) ≤ (3422442323/5000000000)) ∧ ((7290236909/10000000000) ≤ Real.sin (1673/2048) ∧ Real.sin (1673/2048) ≤ (729023691/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((51626677/250000000) ≤ Real.cos (2791/2048) ∧ Real.cos (2791/2048) ≤ (2065067081/10000000000)) ∧ ((9784451847/10000000000) ≤ Real.sin (2791/2048) ∧ Real.sin (2791/2048) ≤ (1223056481/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-3116214603/10000000000) ≤ Real.cos (1933/1024) ∧ Real.cos (1933/1024) ≤ (-1558107301/5000000000)) ∧ ((4751031639/5000000000) ≤ Real.sin (1933/1024) ∧ Real.sin (1933/1024) ≤ (9502063279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp274 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (67/128) 67 128 (2988753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (((27:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1533357/8388608) :=
  rpow_hi 27 (by norm_num) (33/64) 66 128 (1533357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt276 : ((-1466713801/2000000000) ≤ Real.cos (4903/2048) ∧ Real.cos (4903/2048) ≤ (-1833392251/2500000000)) ∧ ((6798438471/10000000000) ≤ Real.sin (4903/2048) ∧ Real.sin (4903/2048) ≤ (849804809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp277 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (67/128) 67 128 (2932397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((28:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3009743/16777216) :=
  rpow_hi 28 (by norm_num) (33/64) 66 128 (3009743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt279 : ((-9665777907/10000000000) ≤ Real.cos (5903/2048) ∧ Real.cos (5903/2048) ≤ (-4832888953/5000000000)) ∧ ((2563735059/10000000000) ≤ Real.sin (5903/2048) ∧ Real.sin (5903/2048) ≤ (128186753/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp280 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (67/128) 67 128 (1439513/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (((29:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1477887/8388608) :=
  rpow_hi 29 (by norm_num) (33/64) 66 128 (1477887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt282 : ((-4887627113/5000000000) ≤ Real.cos (6869/2048) ∧ Real.cos (6869/2048) ≤ (-391010169/400000000)) ∧ ((-65880491/312500000) ≤ Real.sin (6869/2048) ∧ Real.sin (6869/2048) ≤ (-2108175711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp283 : (2828387/16777216) ≤ (((30:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (67/128) 67 128 (2828387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((30:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2904555/16777216) :=
  rpow_hi 30 (by norm_num) (33/64) 66 128 (2904555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt285 : ((-784470651/1000000000) ≤ Real.cos (1951/512) ∧ Real.cos (1951/512) ≤ (-7844706509/10000000000)) ∧ ((-6201659437/10000000000) ≤ Real.sin (1951/512) ∧ Real.sin (1951/512) ≤ (-1550414859/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp286 : (2780257/16777216) ≤ (((31:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (67/128) 67 128 (2780257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((31:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (713965/4194304) :=
  rpow_hi 31 (by norm_num) (33/64) 66 128 (713965/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt288 : ((-4439011301/10000000000) ≤ Real.cos (8709/2048) ∧ Real.cos (8709/2048) ≤ (-44390113/100000000)) ∧ ((-8960757707/10000000000) ≤ Real.sin (8709/2048) ∧ Real.sin (8709/2048) ≤ (-4480378853/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp289 : (2734435/16777216) ≤ (((32:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (67/128) 67 128 (2734435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((32:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2809489/16777216) :=
  rpow_hi 32 (by norm_num) (33/64) 66 128 (2809489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt291 : ((-63439193/2000000000) ≤ Real.cos (4793/1024) ∧ Real.cos (4793/1024) ≤ (-79298991/2500000000)) ∧ ((-999496807/1000000000) ≤ Real.sin (4793/1024) ∧ Real.sin (4793/1024) ≤ (-9994968069/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp292 : (336343/2097152) ≤ (((33:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (67/128) 67 128 (336343/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((33:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (172829/1048576) :=
  rpow_hi 33 (by norm_num) (33/64) 66 128 (172829/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 24 (by norm_num) (17/32) 68 128 (3100861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((24:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (794705/4194304) :=
  rpow_hi 24 (by norm_num) (67/128) 67 128 (794705/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 25 (by norm_num) (17/32) 68 128 (1517169/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((25:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (48619/262144) :=
  rpow_hi 25 (by norm_num) (67/128) 67 128 (48619/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 26 (by norm_num) (17/32) 68 128 (371471/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((26:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3048387/16777216) :=
  rpow_hi 26 (by norm_num) (67/128) 67 128 (3048387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (2912779/16777216) ≤ (((27:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 27 (by norm_num) (17/32) 68 128 (2912779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((27:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1494379/8388608) :=
  rpow_hi 27 (by norm_num) (67/128) 67 128 (1494379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (2857043/16777216) ≤ (((28:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 28 (by norm_num) (17/32) 68 128 (2857043/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((28:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1466201/8388608) :=
  rpow_hi 28 (by norm_num) (67/128) 67 128 (1466201/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (2804275/16777216) ≤ (((29:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 29 (by norm_num) (17/32) 68 128 (2804275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((29:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2879031/16777216) :=
  rpow_hi 29 (by norm_num) (67/128) 67 128 (2879031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1715892031/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6837899149/10000000000) := imul_px (-1715892031/2500000000) (-6837899149/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1565454161/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-382458403/2500000000) := imul_px (-1565454161/10000000000) (-382458403/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (784107969/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3162100851/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1565454161/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-382458403/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-104798947/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2600245513/5000000000) := imul_px (-104798947/200000000) (-2600245513/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2294337209/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2342617183/10000000000) := imul_nn (2294337209/10000000000) (2342617183/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1051757737/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-81535607/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (91110381/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (812783571/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4432009419/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (559447737/1250000000) := imul_nn (4432009419/10000000000) (559447737/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (418862091/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (536643783/2500000000) := imul_nn (418862091/2000000000) (536643783/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (465698789/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2437191721/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2823193503/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2959358703/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2031482573/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1004598933/2500000000) := imul_px (-2031482573/5000000000) (-1004598933/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1775271059/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1720088041/10000000000) := imul_px (-1775271059/10000000000) (-1720088041/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1734471201/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1581204011/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (261980611/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (619635331/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1958293343/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3953484429/10000000000) := imul_nn (1958293343/5000000000) (3953484429/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-806632681/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-18858607/250000000) := imul_px (-806632681/10000000000) (-18858607/250000000) hp6 hs6 (by norm_num)
  have hS6 : (436423097/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1186140209/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (241289763/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (242463191/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-5466313/39062500) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-268879121/2000000000) := imul_px (-5466313/39062500) (-268879121/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3423474593/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (693493179/2000000000) := imul_nn (3423474593/10000000000) (693493179/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (782739357/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1027884813/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (916191089/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3952392277/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2748847569/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2697264507/10000000000) := imul_px (-2748847569/10000000000) (-2697264507/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-433876059/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2114555661/10000000000) := imul_px (-433876059/2000000000) (-2114555661/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-491527053/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-834689847/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1495384061/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (229729577/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (270052883/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2214790531/10000000000) := imul_nn (270052883/1250000000) (2214790531/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1223540479/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2394127481/10000000000) := imul_px (-1223540479/5000000000) (-2394127481/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (48578713/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (545410837/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-951696897/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-111258173/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (247234713/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2523186623/10000000000) := imul_nn (247234713/1000000000) (2523186623/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1795005163/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1850233709/10000000000) := imul_nn (1795005163/10000000000) (1850233709/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1333330991/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (153429873/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (421654133/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (323485711/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-227282307/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-43312443/400000000) := imul_px (-227282307/2000000000) (-43312443/400000000) hp11 hc11 (by norm_num)
  have hi11 : (676696661/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (549997313/2000000000) := imul_nn (676696661/2500000000) (549997313/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1530250447/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (397157277/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (355009491/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4043929409/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1415441219/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2802219447/10000000000) := imul_px (-1415441219/5000000000) (-2802219447/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-24500721/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-6354511/1250000000) := imul_px (-24500721/2500000000) (-6354511/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1300631991/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-408216531/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1726046013/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3993093321/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1155065473/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-550556977/5000000000) := imul_px (-1155065473/10000000000) (-550556977/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-620160731/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1218183627/5000000000) := imul_px (-620160731/2500000000) (-1218183627/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-306962183/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-239693377/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (485724551/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1556726067/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1446675417/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1499526507/10000000000) := imul_nn (1446675417/10000000000) (1499526507/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2121233/9765625) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-265515591/1250000000) := imul_px (-2121233/9765625) (-265515591/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-1009022047/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-418020509/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-120069349/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-567398661/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2500888607/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (505608579/2000000000) := imul_nn (2500888607/10000000000) (505608579/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-477337/100000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1531901/10000000000) := imul_px (-477337/100000000) (-1531901/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (4662083/31250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1055011193/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-124842719/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-284465281/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (754233701/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (779856881/5000000000) := imul_nn (754233701/5000000000) (779856881/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (186450787/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (478279809/2500000000) := imul_nn (186450787/1000000000) (478279809/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1500166981/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (917434037/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15402017/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (672094337/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-201821219/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-177941209/5000000000) := imul_px (-201821219/5000000000) (-177941209/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2311942259/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (468983053/2000000000) := imul_nn (2311942259/10000000000) (468983053/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (649172881/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (331385373/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2928022939/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3689103939/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1896605209/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-369986519/2000000000) := imul_px (-1896605209/10000000000) (-369986519/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (323573969/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (168169981/1250000000) := imul_nn (323573969/2500000000) (168169981/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (140017263/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (292784227/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (844463763/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5034463787/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1111759169/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2191939713/10000000000) := imul_px (-1111759169/5000000000) (-2191939713/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-331816663/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-142362017/5000000000) := imul_px (-331816663/10000000000) (-142362017/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1523432023/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-364009289/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (486312769/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4749739753/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (170735769466608921657/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (8540832711904982837/204800000000000000) := imul_nn (170735769466608921657/4096000000000000000) (8540832711904982837/204800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (130551/32768) (131209/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (2045/512) (329/32768) (by norm_num) hx20
  have hc20r : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6504736681/10000000000) := cos_encl2 _ (2045/512) (isub (-3328133461/5000000000) (-6504736681/10000000000) (imul_py (-6580667647/10000000000) (-1645083989/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-3023971/400000000) (3023971/400000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373157227/500000000) := sin_encl2 _ (2045/512) (iadd (-1519133519/2000000000) (-373157227/500000000) (imul_py (-1882398957/2500000000) (-7529216307/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-66071767/10000000000) (66071767/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6504736681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-373157227/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-363489407/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1404326149/10000000000) := imul_px (-363489407/2500000000) (-1404326149/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-414788761/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-805619777/5000000000) := imul_px (-414788761/2500000000) (-805619777/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2977389651/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2132344727/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (557836777/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3138500199/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (173516467293117359633/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (54249584187200227/1280000000000000) := imul_nn (173516467293117359633/4096000000000000000) (54249584187200227/1280000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1222455/262144) (1227721/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9571/2048) (2633/262144) (by norm_num) hx21
  have hc21r : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29000803/1000000000) := cos_encl2 _ (9571/2048) (isub (-245378273/5000000000) (-29000803/1000000000) (imul_py (-78078427/2000000000) (-390372441/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-100364411/10000000000) (100364411/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987951621/10000000000) := sin_encl2 _ (9571/2048) (iadd (-9996297931/10000000000) (-9987951621/10000000000) (imul_py (-4996188397/5000000000) (-4995936379/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-3921137/10000000000) (3921137/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-29000803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9987951621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-52287379/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-15266707/2500000000) := imul_px (-52287379/5000000000) (-15266707/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-2130099831/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-131447337/625000000) := imul_px (-2130099831/10000000000) (-131447337/625000000) hp21 hs21 (by norm_num)
  have hS21 : (-3081964409/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-438682311/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (101247277/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1035342807/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (176167782544196759389/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (8812562034527116263/204800000000000000) := imul_nn (176167782544196759389/4096000000000000000) (8812562034527116263/204800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1392141/262144) (1397491/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (10897/2048) (2675/262144) (by norm_num) hx22
  have hc22r : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5799381943/10000000000) := cos_encl2 _ (10897/2048) (isub (2815809977/5000000000) (5799381943/10000000000) (imul_nn (2857676079/5000000000) (5715649739/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-20933051/2500000000) (20933051/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4073408303/5000000000) := sin_encl2 _ (10897/2048) (iadd (-4131946203/5000000000) (-4073408303/5000000000) (imul_py (-4102784057/5000000000) (-4102570449/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-14581073/2500000000) (14581073/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5799381943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4073408303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1157950817/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (4714581/39062500) := imul_nn (1157950817/10000000000) (4714581/39062500) hp22 hc22 (by norm_num)
  have hi22 : (-13436187/78125000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-335023067/2000000000) := imul_px (-13436187/78125000) (-335023067/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-240501699/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-986478819/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1618584659/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-39985783/625000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (48167911/1000000000) (11837193/125000000) hM hS22 (by norm_num)
  have e2 := imul_px (-22532152651/10000000000) (-4450995567/5000000000) hT hI22 (by norm_num)
  have e3 := icmul (12737458987/5000000000) (51860391/19531250) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (3424444433/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (9298752249/5000000000) := iadd (3424444433/10000000000) (9298752249/5000000000) (iadd (-22050473541/10000000000) (-3977507847/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-26783997807/10000000000) (-6863084391/5000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (312388929/10000000000) (796647137/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-147798057/39062500) (-3685253737/1000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (4635946213/5000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (23797744881/10000000000) := isub (4635946213/5000000000) (23797744881/10000000000) (isub (-1723790309/625000000) (-14038557711/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-297018603/5000000000) (-70675709/1250000000) hM hr22 (by norm_num)
  have u2 := imul_px (-23941605711/10000000000) (-23308068429/10000000000) hT hi22 (by norm_num)
  have hY := iadd (-24535642917/10000000000) (-23873474101/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8056041371/5000000000) (16801588039/10000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (817927409/10000000000) (846479781/10000000000) hM hi22 (by norm_num)
  have hYI := isub (15265602961/10000000000) (1598366063/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-388086549759/2000000000) (-387711769223/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (543527603/2500000000) (815677643/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-234197180653/10000000000) (-112237789983/5000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-70141423/1250000000) (-364188569/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-234758312037/10000000000) (-44967953707/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (62937823/2500000000) (19689361/500000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (81182741273/2500000000) (20857613819/625000000) hw hi22 (by norm_num)
  have hZI := isub (-83367517453/2500000000) (-20271073617/625000000) g3 g4 (by norm_num)
  have hPR2 : (3617986363/2500000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (3751707521/1250000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16917907/10000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (2987278697/2000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3617986363/2500000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16917907/10000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (65/128) (131/256) (14255/1024) (1745787/8388608) (3617986363/2500000000) (16917907/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1369001933/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1363881987/2000000000) := imul_px (-1369001933/2000000000) (-1363881987/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-390305329/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-762848523/5000000000) := imul_px (-390305329/2500000000) (-762848523/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (630998067/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (636118013/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-390305329/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-762848523/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp65 rp66 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2608754241/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5178221051/10000000000) := imul_px (-2608754241/5000000000) (-5178221051/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2284512207/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (466517093/2000000000) := imul_nn (2284512207/10000000000) (466517093/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2062518147/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-998815493/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (723290891/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (806888419/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2204037079/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4451410811/10000000000) := imul_nn (2204037079/5000000000) (4451410811/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2083000039/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (426996443/2000000000) := imul_nn (2083000039/10000000000) (426996443/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2345556011/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (98151193/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (280629093/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1470935317/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1009375469/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-49915147/125000000) := imul_px (-1009375469/2500000000) (-49915147/125000000) hp5 hc5 (by norm_num)
  have hi5 : (-220518143/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-427326989/2500000000) := imul_px (-220518143/1250000000) (-427326989/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-338389173/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-307886387/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (521072893/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (616281339/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (972317559/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3925910391/10000000000) := imul_nn (972317559/2500000000) (3925910391/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-801006727/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-93635383/1250000000) := imul_px (-801006727/10000000000) (-93635383/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2197324371/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (298309807/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (241139059/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (241739807/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-6943897/50000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-266843079/2000000000) := imul_px (-6943897/50000000) (-266843079/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (849387727/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3441208629/10000000000) := imul_nn (849387727/2500000000) (3441208629/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (808544971/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1052263061/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3638689967/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3924688243/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-272660973/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-107017759/400000000) := imul_px (-272660973/1000000000) (-107017759/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-86073211/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-209744917/1000000000) := imul_px (-86073211/400000000) (-209744917/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1918064759/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-811590457/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (371714923/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1827239073/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2141959607/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2195862657/10000000000) := imul_nn (2141959607/10000000000) (2195862657/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2426167901/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1186833367/5000000000) := imul_px (-2426167901/10000000000) (-1186833367/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3498357/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (572681743/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-939308209/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-546427661/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1225104633/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1250296967/5000000000) := imul_nn (1225104633/5000000000) (1250296967/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1778932347/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1833666661/10000000000) := imul_nn (1778932347/10000000000) (1833666661/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1337052057/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3073275677/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (419812069/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1287239/10000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-22516337/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-53635799/500000000) := imul_px (-22516337/200000000) (-53635799/500000000) hp11 hc11 (by norm_num)
  have hi11 : (536310231/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1362174317/5000000000) := imul_nn (536310231/2000000000) (1362174317/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (48383977/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2000559697/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3521175293/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2005793817/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2803537009/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2775150731/10000000000) := imul_px (-2803537009/10000000000) (-2775150731/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-97056207/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2013801/400000000) := imul_px (-97056207/10000000000) (-2013801/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-251049949/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-387295517/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1712059543/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3961242609/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp85 rp86 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1143550147/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-272534163/2500000000) := imul_px (-1143550147/10000000000) (-272534163/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2455912369/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-603019613/2500000000) := imul_px (-2455912369/10000000000) (-603019613/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-599699973/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-932363843/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (968206717/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1549164157/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp87 rp88 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (71591939/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (742073761/5000000000) := imul_nn (71591939/500000000) (742073761/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2149865327/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-210234039/1000000000) := imul_px (-2149865327/10000000000) (-210234039/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-120870139/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-95145041/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-118165861/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-553176233/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp89 rp90 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (61864327/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2501441429/10000000000) := imul_nn (61864327/250000000) (2501441429/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-47231419/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-757891/5000000000) := imul_px (-47231419/10000000000) (-757891/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (23556437/156250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (424172253/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1228890029/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-110938403/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp91 rp92 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (74610921/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1542912499/10000000000) := imul_nn (74610921/500000000) (1542912499/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1844423673/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1892511083/10000000000) := imul_nn (1844423673/10000000000) (1892511083/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (749957597/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (915943441/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (153883411/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (334454767/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp93 rp94 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-399199833/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-351965457/10000000000) := imul_px (-399199833/10000000000) (-351965457/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1829197/8000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1159553227/5000000000) := imul_nn (1829197/8000000) (1159553227/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (520126111/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3311808307/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1451014947/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1828462761/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp95 rp96 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-468828019/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-914581639/5000000000) := imul_px (-468828019/2500000000) (-914581639/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (127976473/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1330255531/10000000000) := imul_nn (127976473/1000000000) (1330255531/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (725318479/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1482645029/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (65340541/156250000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4987181053/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp97 rp98 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2198090611/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-541718283/2500000000) := imul_px (-2198090611/10000000000) (-541718283/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-41002759/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-281467987/10000000000) := imul_px (-41002759/1250000000) (-281467987/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-368193033/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-684228103/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (481721569/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2352856533/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp99 rp100 h1 h2
  have hx20r : (170735769466608921657/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (8540832711904982837/204800000000000000) := imul_nn (170735769466608921657/4096000000000000000) (8540832711904982837/204800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (130551/32768) (131209/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (2045/512) (329/32768) (by norm_num) hx20
  have hc20r : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6504736681/10000000000) := cos_encl2 _ (2045/512) (isub (-3328133461/5000000000) (-6504736681/10000000000) (imul_py (-6580667647/10000000000) (-1645083989/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-3023971/400000000) (3023971/400000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373157227/500000000) := sin_encl2 _ (2045/512) (iadd (-1519133519/2000000000) (-373157227/500000000) (imul_py (-1882398957/2500000000) (-7529216307/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-66071767/10000000000) (66071767/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6504736681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-373157227/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1437042429/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1387988331/10000000000) := imul_px (-1437042429/10000000000) (-1387988331/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1639852599/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-796247261/5000000000) := imul_px (-1639852599/10000000000) (-796247261/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2909814561/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1036108217/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2213919953/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (194576159/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp101 rp102 h1 h2
  have hx21r : (173516467293117359633/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (54249584187200227/1280000000000000) := imul_nn (173516467293117359633/4096000000000000000) (54249584187200227/1280000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1222455/262144) (1227721/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9571/2048) (2633/262144) (by norm_num) hx21
  have hc21r : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29000803/1000000000) := cos_encl2 _ (9571/2048) (isub (-245378273/5000000000) (-29000803/1000000000) (imul_py (-78078427/2000000000) (-390372441/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-100364411/10000000000) (100364411/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987951621/10000000000) := sin_encl2 _ (9571/2048) (iadd (-9996297931/10000000000) (-9987951621/10000000000) (imul_py (-4996188397/5000000000) (-4995936379/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-3921137/10000000000) (3921137/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-29000803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9987951621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-51669239/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-60344869/10000000000) := imul_px (-51669239/5000000000) (-60344869/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-42098357/200000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-207829291/1000000000) := imul_px (-42098357/200000000) (-207829291/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3013153039/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2132561303/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (109002103/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (517462817/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp103 rp104 h1 h2
  have hx22r : (176167782544196759389/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (8812562034527116263/204800000000000000) := imul_nn (176167782544196759389/4096000000000000000) (8812562034527116263/204800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1392141/262144) (1397491/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (10897/2048) (2675/262144) (by norm_num) hx22
  have hc22r : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5799381943/10000000000) := cos_encl2 _ (10897/2048) (isub (2815809977/5000000000) (5799381943/10000000000) (imul_nn (2857676079/5000000000) (5715649739/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-20933051/2500000000) (20933051/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4073408303/5000000000) := sin_encl2 _ (10897/2048) (iadd (-4131946203/5000000000) (-4073408303/5000000000) (imul_py (-4102784057/5000000000) (-4102570449/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-14581073/2500000000) (14581073/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5799381943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4073408303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1144053379/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (238489417/2000000000) := imul_nn (1144053379/10000000000) (238489417/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-33983809/200000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-206876377/1250000000) := imul_px (-33983809/200000000) (-206876377/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-93454983/500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-470057109/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1590188347/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-310042691/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (28460489/625000000) (912646319/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-5534212619/2500000000) (-2157014537/2500000000) hT hI22 (by norm_num)
  have e3 := icmul (12584587169/5000000000) (2623383587/1000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (1743845843/5000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (18518424041/10000000000) := iadd (1743845843/5000000000) (18518424041/10000000000) (iadd (-5420370663/2500000000) (-7715411829/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-26019546537/10000000000) (-6540518753/5000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (4693029/156250000) (388229577/5000000000) hM hI22 (by norm_num)
  have f3 := icmul (-373821899/100000000) (-2275640147/625000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (9614236661/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (12000399269/5000000000) := isub (9614236661/10000000000) (12000399269/5000000000) (isub (-26796005691/10000000000) (-6690695681/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-291124777/5000000000) (-110830171/2000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-23654257681/10000000000) (-2302833077/1000000000) hT hi22 (by norm_num)
  have hY := iadd (-4847301447/2000000000) (-188659853/80000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1989838691/1250000000) (16599934763/10000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (20041149/250000000) (829682837/10000000000) hM hi22 (by norm_num)
  have hYI := isub (15089026691/10000000000) (15798288803/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-485107958317/2500000000) (-484639482647/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1630582809/5000000000) (2175140381/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-231386228323/10000000000) (-221781375087/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-739195553/10000000000) (-269863251/5000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-58031355969/2500000000) (-222321101589/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (186547377/5000000000) (259373981/5000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (320833473027/10000000000) (329716323997/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-329343229243/10000000000) (-64062945013/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1799958691/1250000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (1191782091/400000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (467580027/10000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (15242971841/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1799958691/1250000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (467580027/10000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (131/256) (33/64) (14255/1024) (862417/4194304) (1799958691/1250000000) (467580027/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (56939/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (56939/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp106 rp107 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19733553656976663563/2048000000000000000) := imul_nn (1232762260624206399/128000000000000000) (19733553656976663563/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1757637/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6861/2048) (1221/524288) (by norm_num) hx2
  have hc2r : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889283723/5000000000) := cos_encl2 _ (6861/2048) (isub (-2447058849/2500000000) (-4889283723/5000000000) (imul_py (-9783414687/10000000000) (-1956677631/2000000000) pt105.1 hd2.1 (by norm_num)) (imul_nx (-4820709/10000000000) (4820709/10000000000) pt105.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511796299/2500000000) := sin_encl2 _ (6861/2048) (iadd (-2092759467/10000000000) (-511796299/2500000000) (imul_py (-2069975139/10000000000) (-517492381/2500000000) pt105.2 hd2.1 (by norm_num)) (imul_nx (-2848041/1250000000) (2848041/1250000000) pt105.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4889283723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-511796299/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6846772883/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6803067007/10000000000) := imul_px (-6846772883/10000000000) (-6803067007/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1463864343/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-178031421/1250000000) := imul_px (-1463864343/10000000000) (-178031421/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3153227117/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3196932993/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1463864343/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-178031421/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62553885104524134061/4096000000000000000) := imul_nn (1953881955394576073/128000000000000000) (62553885104524134061/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (709353/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2767/1024) (1001/262144) (by norm_num) hx3
  have hc3r : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2258392803/2500000000) := cos_encl2 _ (2767/1024) (isub (-2266531971/2500000000) (-2258392803/2500000000) (imul_py (-4524941269/5000000000) (-4524908279/5000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-8122673/5000000000) (8122673/5000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2144461307/5000000000) := sin_encl2 _ (2767/1024) (iadd (2109888713/5000000000) (2144461307/5000000000) (imul_nn (4254334511/10000000000) (4254365529/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_nx (-6911417/2000000000) (6911417/2000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2258392803/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2144461307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-643156001/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1270738611/2500000000) := imul_px (-643156001/1250000000) (-1270738611/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2374358481/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (304258483/1250000000) := imul_nn (2374358481/10000000000) (304258483/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1992020891/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1886021451/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (455247069/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (63113531/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp112 rp113 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3946710731392804621/204800000000000000) := imul_nn (2465524521250066803/128000000000000000) (3946710731392804621/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (221057/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (427/1024) (2433/524288) (by norm_num) hx4
  have hc4r : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832381533/2000000000) := cos_encl2 _ (427/1024) (isub (9124219389/10000000000) (1832381533/2000000000) (imul_nn (4571507151/5000000000) (571444547/625000000) pt111.1 hd4.1 (by norm_num)) (imul_px (-18794913/10000000000) (18794913/10000000000) pt111.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (511568933/1250000000) := sin_encl2 _ (427/1024) (iadd (4007649173/10000000000) (511568933/1250000000) (imul_nn (4050078513/10000000000) (1012530531/2500000000) pt111.2 hd4.1 (by norm_num)) (imul_px (-2121467/500000000) (2121467/500000000) pt111.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832381533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (511568933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (552032707/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4482794843/10000000000) := imul_nn (552032707/1250000000) (4482794843/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (96988173/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (200242889/1000000000) := imul_nn (96988173/500000000) (200242889/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (484848153/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (162298337/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1425128799/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1506122693/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp115 rp116 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9163978529613589561/409600000000000000) := imul_nn (5724770654524775019/256000000000000000) (9163978529613589561/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841661/524288) (1847299/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7205/2048) (2819/524288) (by norm_num) hx5
  have hc5r : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9279766223/10000000000) := cos_encl2 _ (7205/2048) (isub (-4659717839/5000000000) (-9279766223/10000000000) (imul_py (-1859933633/2000000000) (-1162441717/1250000000) pt114.1 hd5.1 (by norm_num)) (imul_nx (-19767513/10000000000) (19767513/10000000000) pt114.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1813189471/5000000000) := sin_encl2 _ (7205/2048) (iadd (-3726437293/10000000000) (-1813189471/5000000000) (imul_py (-367643469/1000000000) (-735276309/2000000000) pt114.2 hd5.1 (by norm_num)) (imul_nx (-50002603/10000000000) (50002603/10000000000) pt114.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9279766223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1813189471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2032138807/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-799281523/2000000000) := imul_px (-2032138807/5000000000) (-799281523/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1625127979/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-97608119/625000000) := imul_px (-1625127979/10000000000) (-97608119/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-1640036849/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1399634223/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1225129619/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (725257741/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp118 rp119 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20404198483685379871/819200000000000000) := imul_nn (6373288432040869397/256000000000000000) (20404198483685379871/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6352685/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12395/2048) (6445/1048576) (by norm_num) hx6
  have hc6r : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218573393/1250000000) := cos_encl2 _ (12395/2048) (isub (4860132949/5000000000) (1218573393/1250000000) (imul_nn (9734334581/10000000000) (9734518461/10000000000) pt117.1 hd6.1 (by norm_num)) (imul_nx (-14068683/10000000000) (14068683/10000000000) pt117.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229043251/10000000000) := sin_encl2 _ (12395/2048) (iadd (-2348751581/10000000000) (-2229043251/10000000000) (imul_py (-457783807/2000000000) (-2288875797/10000000000) pt117.2 hd6.1 (by norm_num)) (imul_px (-29916273/5000000000) (29916273/5000000000) pt117.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1218573393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2229043251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3805085453/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3869970181/10000000000) := imul_nn (3805085453/10000000000) (3869970181/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-466200817/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-174515803/2000000000) := imul_px (-466200817/5000000000) (-174515803/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (541262151/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1235167979/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (58545597/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (577936467/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp121 rp122 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27699544494277799889/1024000000000000000) := imul_nn (6921602400186426103/256000000000000000) (27699544494277799889/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998593/524288) (1005375/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/1024) (3391/524288) (by norm_num) hx7
  have hc7r : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163850237/500000000) := cos_encl2 _ (1957/1024) (isub (-27192091/80000000) (-163850237/500000000) (imul_py (-417255371/1250000000) (-3337973147/10000000000) pt120.1 hd7.1 (by norm_num)) (imul_px (-60968407/10000000000) (60968407/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1889602769/2000000000) := sin_encl2 _ (1957/1024) (iadd (9404636959/10000000000) (1889602769/2000000000) (imul_nn (4713113409/5000000000) (4713211993/5000000000) pt120.2 hd7.1 (by norm_num)) (imul_nx (-21589859/10000000000) (21589859/10000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-163850237/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1889602769/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-623116341/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1183370809/10000000000) := imul_px (-623116341/5000000000) (-1183370809/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1698070911/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (866018257/2500000000) := imul_nn (1698070911/5000000000) (866018257/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (459407961/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1286965149/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3688869807/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (808401899/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp124 rp125 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118401321941758914653/4096000000000000000) := imul_nn (7396573563751850857/256000000000000000) (118401321941758914653/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3957387/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7715/2048) (7307/1048576) (by norm_num) hx8
  have hc8r : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504107733/625000000) := cos_encl2 _ (7715/2048) (isub (-8147521733/10000000000) (-504107733/625000000) (imul_py (-8106721147/10000000000) (-4053262157/5000000000) pt123.1 hd8.1 (by norm_num)) (imul_nx (-20400293/5000000000) (20400293/5000000000) pt123.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899185101/5000000000) := sin_encl2 _ (7715/2048) (iadd (-5911495707/10000000000) (-2899185101/5000000000) (imul_py (-1171000807/2000000000) (-2927430937/5000000000) pt123.2 hd8.1 (by norm_num)) (imul_nx (-7061459/1250000000) (7061459/1250000000) pt123.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-504107733/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899185101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2788495541/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-543202793/2000000000) := imul_px (-2788495541/10000000000) (-543202793/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-80928557/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-244064497/1250000000) := imul_px (-80928557/400000000) (-244064497/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-1869679619/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-89315551/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (832827941/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2089493519/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp127 rp128 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125107770208997763229/4096000000000000000) := imul_nn (1953881955395401297/64000000000000000) (125107770208997763229/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2829301/524288) (2837003/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11067/2048) (3851/524288) (by norm_num) hx9
  have hc9r : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286579449/2000000000) := cos_encl2 _ (11067/2048) (isub (3159779489/5000000000) (1286579449/2000000000) (imul_nn (6376142107/10000000000) (1594078529/2500000000) pt126.1 hd9.1 (by norm_num)) (imul_nx (-56583129/10000000000) (56583129/10000000000) pt126.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3828186453/5000000000) := sin_encl2 _ (11067/2048) (iadd (-1550050263/2000000000) (-3828186453/5000000000) (imul_py (-1540683203/2000000000) (-3851604103/5000000000) pt126.2 hd9.1 (by norm_num)) (imul_px (-468353/100000000) (468353/100000000) pt126.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286579449/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3828186453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (400156841/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2071932189/10000000000) := imul_nn (400156841/2000000000) (2071932189/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1248115317/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1212010999/5000000000) := imul_px (-1248115317/5000000000) (-1212010999/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (65552293/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (642883373/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-25955461/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-334528479/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp130 rp131 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65553446305019387391/2048000000000000000) := imul_nn (819029517577649227/25600000000000000) (65553446305019387391/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (605367/1048576) (621385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (599/1024) (8009/1048576) (by norm_num) hx10
  have hc10r : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189755467/5000000000) := cos_encl2 _ (599/1024) (isub (4147459491/5000000000) (4189755467/5000000000) (imul_nn (104213667/125000000) (2084334139/2500000000) pt129.1 hd10.1 (by norm_num)) (imul_px (-21087189/5000000000) (21087189/5000000000) pt129.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5585348541/10000000000) := sin_encl2 _ (599/1024) (iadd (682228337/1250000000) (5585348541/10000000000) (imul_nn (2760753543/5000000000) (5521668151/10000000000) pt129.2 hd10.1 (by norm_num)) (imul_px (-6368039/1000000000) (6368039/1000000000) pt129.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189755467/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5585348541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1242637473/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1278097207/5000000000) := imul_nn (1242637473/5000000000) (1278097207/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (327048401/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (425956743/2500000000) := imul_nn (327048401/2000000000) (425956743/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (654094883/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3199077787/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (804667253/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1369298493/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp133 rp134 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136533758937917235957/4096000000000000000) := imul_nn (4264656742670236369/128000000000000000) (136533758937917235957/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994077/1048576) (2010787/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3911/2048) (8355/1048576) (by norm_num) hx11
  have hc11r : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3248977481/10000000000) := cos_encl2 _ (3911/2048) (isub (-3399379299/10000000000) (-3248977481/10000000000) (imul_py (-3324231153/10000000000) (-3324125627/10000000000) pt132.1 hd11.1 (by norm_num)) (imul_px (-37574073/5000000000) (37574073/5000000000) pt132.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9457790887/10000000000) := sin_encl2 _ (3911/2048) (iadd (9404516887/10000000000) (9457790887/10000000000) (imul_nn (294718881/312500000) (4715651791/5000000000) pt132.2 hd11.1 (by norm_num)) (imul_nx (-5297461/2000000000) (5297461/2000000000) pt132.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3248977481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9457790887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-987260487/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-926067113/10000000000) := imul_px (-987260487/10000000000) (-926067113/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2680601469/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (549353421/2000000000) := imul_nn (2680601469/10000000000) (549353421/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (325823809/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1136505337/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1742634361/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2058032799/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp136 rp137 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141488099732329778527/4096000000000000000) := imul_nn (8838812953292583091/256000000000000000) (141488099732329778527/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630657/524288) (1639487/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6387/2048) (4415/524288) (by norm_num) hx12
  have hc12r : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999016547/2000000000) := cos_encl2 _ (6387/2048) (isub (-9999300449/10000000000) (-1999016547/2000000000) (imul_py (-9997368827/10000000000) (-9997014357/10000000000) pt135.1 hd12.1 (by norm_num)) (imul_px (-965811/5000000000) (965811/5000000000) pt135.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62714053/2000000000) := sin_encl2 _ (6387/2048) (iadd (72593779/5000000000) (62714053/2000000000) (imul_nn (57343711/2500000000) (229382979/10000000000) pt135.2 hd12.1 (by norm_num)) (imul_nx (-42093643/5000000000) (42093643/5000000000) pt135.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1999016547/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (62714053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2776623427/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2722088233/10000000000) := imul_px (-2776623427/10000000000) (-2722088233/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (39540777/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (43536373/5000000000) := imul_nn (39540777/10000000000) (43536373/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-573752191/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-449077559/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3524809499/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (525392293/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp139 rp140 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14604565146455330177/409600000000000000) := imul_nn (9123524864487350643/256000000000000000) (14604565146455330177/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4446017/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4333/1024) (9025/1048576) (by norm_num) hx13
  have hc13r : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-284355207/625000000) := cos_encl2 _ (4333/1024) (isub (-2351232653/5000000000) (-284355207/625000000) (imul_py (-925231997/2000000000) (-4625988633/10000000000) pt138.1 hd13.1 (by norm_num)) (imul_nx (-76305321/10000000000) (76305321/10000000000) pt138.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412721147/5000000000) := sin_encl2 _ (4333/1024) (iadd (-2226351141/2500000000) (-4412721147/5000000000) (imul_py (-4432793809/5000000000) (-221631481/250000000) pt138.2 hd13.1 (by norm_num)) (imul_nx (-19908473/5000000000) (19908473/5000000000) pt138.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-284355207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4412721147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1252993407/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-148528997/1250000000) := imul_px (-1252993407/10000000000) (-148528997/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2372885811/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1152461833/5000000000) := imul_px (-2372885811/10000000000) (-1152461833/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2400497789/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-327461907/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (143990461/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (949107339/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp142 rp143 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18783160661376759841/512000000000000000) := imul_nn (117339086517976703/3200000000000000) (18783160661376759841/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2753833/524288) (2762967/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10775/2048) (4567/524288) (by norm_num) hx14
  have hc14r : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058261423/2000000000) := cos_encl2 _ (10775/2048) (isub (5142479331/10000000000) (1058261423/2000000000) (imul_nn (5216794257/10000000000) (5216992189/10000000000) pt141.1 hd14.1 (by norm_num)) (imul_nx (-37157463/5000000000) (37157463/5000000000) pt141.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8485526721/10000000000) := sin_encl2 _ (10775/2048) (iadd (-4288369693/5000000000) (-8485526721/10000000000) (imul_py (-8531294891/10000000000) (-533185701/625000000) pt141.2 hd14.1 (by norm_num)) (imul_px (-9088899/2000000000) (9088899/2000000000) pt141.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1058261423/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8485526721/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1291950607/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1357034859/10000000000) := imul_nn (1291950607/10000000000) (1357034859/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2199633109/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1065913997/5000000000) := imul_px (-2199633109/10000000000) (-1065913997/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-554273591/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-70068669/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1047709421/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-58403329/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp145 rp146 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602319025002381401/16000000000000000) := imul_nn (9632534565317220947/256000000000000000) (602319025002381401/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6531865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12739/2048) (9497/1048576) (by norm_num) hx15
  have hc15r : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (199717593/200000000) := cos_encl2 _ (12739/2048) (isub (9974071321/10000000000) (199717593/200000000) (imul_nn (155933919/156250000) (1996036031/2000000000) pt144.1 hd15.1 (by norm_num)) (imul_nx (-1139899/2000000000) (1139899/2000000000) pt144.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107774361/2000000000) := sin_encl2 _ (12739/2048) (iadd (-719679499/10000000000) (-107774361/2000000000) (imul_py (-314644279/5000000000) (-314631373/5000000000) pt144.2 hd15.1 (by norm_num)) (imul_px (-90390941/10000000000) (90390941/10000000000) pt144.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (199717593/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-107774361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1208459081/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2471522499/10000000000) := imul_nn (1208459081/5000000000) (2471522499/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-89060961/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-3264487/250000000) := imul_px (-89060961/5000000000) (-3264487/250000000) hp15 hs15 (by norm_num)
  have hS15 : (65418549/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2191247823/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1225831343/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-91048199/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp148 rp149 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39467107313915462691/1024000000000000000) := imul_nn (4931049042501780497/128000000000000000) (39467107313915462691/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864765/1048576) (884227/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (427/512) (9731/1048576) (by norm_num) hx16
  have hc16r : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (848504087/1250000000) := cos_encl2 _ (427/512) (isub (1662570569/2500000000) (848504087/1250000000) (imul_nn (1343802563/2000000000) (6719302157/10000000000) pt147.1 hd16.1 (by norm_num)) (imul_px (-68730539/10000000000) (68730539/10000000000) pt147.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7468501147/10000000000) := sin_encl2 _ (427/512) (iadd (7343469229/10000000000) (7468501147/10000000000) (imul_nn (7405825729/10000000000) (7406144647/10000000000) pt147.2 hd16.1 (by norm_num)) (imul_px (-124713/20000000) (124713/20000000) pt147.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (848504087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7468501147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (778983511/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (16250617/100000000) := imul_nn (778983511/5000000000) (16250617/100000000) hp16 hc16 (by norm_num)
  have hi16 : (430090123/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (446991629/2500000000) := imul_nn (430090123/2500000000) (446991629/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1433169001/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3816309523/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (494529149/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (35594343/250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp151 rp152 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161320334597267843229/4096000000000000000) := imul_nn (2519434966201154183/64000000000000000) (161320334597267843229/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873881/524288) (883815/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3433/2048) (4967/524288) (by norm_num) hx17
  have hc17r : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-479259387/5000000000) := cos_encl2 _ (3433/2048) (isub (-35843409/312500000) (-479259387/5000000000) (imul_py (-526388777/5000000000) (-263182577/2500000000) pt150.1 hd17.1 (by norm_num)) (imul_px (-47105767/5000000000) (47105767/5000000000) pt150.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954402367/10000000000) := sin_encl2 _ (3433/2048) (iadd (1986801697/2000000000) (9954402367/10000000000) (imul_nn (994398229/1000000000) (4972214281/5000000000) pt150.2 hd17.1 (by norm_num)) (imul_nx (-1994761/2000000000) (1994761/2000000000) pt150.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-479259387/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9954402367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-266139473/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-8701561/400000000) := imul_px (-266139473/10000000000) (-8701561/400000000) hp17 hc17 (by norm_num)
  have hi17 : (1127278141/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1154875587/5000000000) := imul_nn (1127278141/5000000000) (1154875587/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2600198529/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1799385249/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2749085431/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1866762447/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp154 rp155 h1 h2
  have hx18r : (1285131542854163971/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8228743876145034967/204800000000000000) := imul_nn (1285131542854163971/32000000000000000) (8228743876145034967/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2580647/1048576) (2600793/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1265/512) (10073/1048576) (by norm_num) hx18
  have hc18r : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7772607187/10000000000) := cos_encl2 _ (1265/512) (isub (-315696433/400000000) (-7772607187/10000000000) (imul_py (-7832689711/10000000000) (-7832328301/10000000000) pt153.1 hd18.1 (by norm_num)) (imul_px (-29860557/5000000000) (29860557/5000000000) pt153.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (314603669/500000000) := sin_encl2 _ (1265/512) (iadd (6141299229/10000000000) (314603669/500000000) (imul_nn (3108271439/5000000000) (6216829731/10000000000) pt153.2 hd18.1 (by norm_num)) (imul_nx (-75243649/10000000000) (75243649/10000000000) pt153.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7772607187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (314603669/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-35562321/200000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1712023369/10000000000) := imul_px (-35562321/200000000) (-1712023369/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1352705411/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (177196121/1250000000) := imul_nn (1352705411/10000000000) (177196121/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (822082479/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1886747129/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2050895421/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2575546931/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp157 rp158 h1 h2
  have hx19r : (10473369448891679943/256000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20956676379351118063/512000000000000000) := imul_nn (10473369448891679943/256000000000000000) (20956676379351118063/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1684239/524288) (1694449/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6599/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4979622999/5000000000) := cos_encl2 _ (6599/2048) (isub (-9975392797/10000000000) (-4979622999/5000000000) (imul_py (-9967555653/10000000000) (-4983541571/5000000000) pt156.1 hd19.1 (by norm_num)) (imul_nx (-979643/1250000000) (979643/1250000000) pt156.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141557833/2000000000) := sin_encl2 _ (6599/2048) (iadd (-225483949/2500000000) (-141557833/2000000000) (imul_py (-804881559/10000000000) (-402421701/5000000000) pt156.2 hd19.1 (by norm_num)) (imul_nx (-97054237/10000000000) (97054237/10000000000) pt156.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4979622999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-141557833/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1707509/7812500) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-213244853/1000000000) := imul_px (-1707509/7812500) (-213244853/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-197614401/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-151550023/10000000000) := imul_px (-197614401/10000000000) (-151550023/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1363529041/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-245701401/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3904176441/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4999543839/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp160 rp161 h1 h2
  have hx20r : (10655819697028195293/256000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170573999923941710893/4096000000000000000) := imul_nn (10655819697028195293/256000000000000000) (170573999923941710893/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4115847/1048576) (4136569/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8059/2048) (10361/1048576) (by norm_num) hx20
  have hc20r : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-54242323/78125000) := cos_encl2 _ (8059/2048) (isub (-3542110641/5000000000) (-54242323/78125000) (imul_py (-7013790511/10000000000) (-1402689623/2000000000) pt159.1 hd20.1 (by norm_num)) (imul_nx (-70430771/10000000000) (70430771/10000000000) pt159.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14116467/20000000) := sin_encl2 _ (8059/2048) (iadd (-7197188269/10000000000) (-14116467/20000000) (imul_py (-7127884867/10000000000) (-3563768451/5000000000) pt159.2 hd20.1 (by norm_num)) (imul_nx (-34651701/5000000000) (34651701/5000000000) pt159.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-54242323/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-14116467/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-755820773/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-289447633/2000000000) := imul_px (-755820773/5000000000) (-289447633/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-95984163/625000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-367813603/2500000000) := imul_px (-95984163/625000000) (-367813603/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2875170587/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-846469783/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2368429833/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3528289427/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp163 rp164 h1 h2
  have hx21r : (10829366310978864917/256000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1083450394259906603/25600000000000000) := imul_nn (10829366310978864917/256000000000000000) (1083450394259906603/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (603337/131072) (606007/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (1181/256) (1335/131072) (by norm_num) hx21
  have hc21r : (-1090808263/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-177610343/2000000000) := cos_encl2 _ (1181/256) (isub (-1090808263/10000000000) (-177610343/2000000000) (imul_py (-989455651/10000000000) (-989404327/10000000000) pt162.1 hd21.1 (by norm_num)) (imul_nx (-25338153/2500000000) (25338153/2500000000) pt162.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9961006321/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940334479/10000000000) := sin_encl2 _ (1181/256) (iadd (-9961006321/10000000000) (-9940334479/10000000000) (imul_py (-2487732119/2500000000) (-2487603081/2500000000) pt162.2 hd21.1 (by norm_num)) (imul_nx (-2015569/2000000000) (2015569/2000000000) pt162.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1090808263/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-177610343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9961006321/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9940334479/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-113487851/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-180442459/10000000000) := imul_px (-113487851/5000000000) (-180442459/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1036344551/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-50494199/250000000) := imul_px (-1036344551/5000000000) (-50494199/250000000) hp21 hs21 (by norm_num)
  have hS21 : (-3102146289/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-74935281/400000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (295740731/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1508521467/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp166 rp167 h1 h2
  have hx22r : (10994838006592175761/256000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176000866251820229007/4096000000000000000) := imul_nn (10994838006592175761/256000000000000000) (176000866251820229007/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1376117/262144) (1381515/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (2693/512) (2699/262144) (by norm_num) hx22
  have hc22r : (5116298057/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058481051/2000000000) := cos_encl2 _ (2693/512) (isub (5116298057/10000000000) (1058481051/2000000000) (imul_nn (520421373/1000000000) (2602244791/5000000000) pt165.1 hd22.1 (by norm_num)) (imul_nx (-87915673/10000000000) (87915673/10000000000) pt165.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1074064069/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848489049/1000000000) := sin_encl2 _ (2693/512) (iadd (-1074064069/1250000000) (-848489049/1000000000) (imul_py (-4269463907/5000000000) (-2134618807/2500000000) pt165.2 hd22.1 (by norm_num)) (imul_px (-26792369/5000000000) (26792369/5000000000) pt165.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5116298057/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1058481051/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1074064069/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-848489049/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (126821003/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (537572053/5000000000) := imul_nn (126821003/1250000000) (537572053/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1745555901/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-420640983/2500000000) := imul_px (-1745555901/10000000000) (-420640983/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-417515653/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-798237919/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-144981517/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-34808493/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp169 rp170 h1 h2
  have hx23r : (5576476463028314371/128000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178531905160840946133/4096000000000000000) := imul_nn (5576476463028314371/128000000000000000) (178531905160840946133/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6152095/1048576) (6173793/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12037/2048) (10849/1048576) (by norm_num) hx23
  have hc23r : (9146760997/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9228927857/10000000000) := cos_encl2 _ (12037/2048) (isub (9146760997/10000000000) (9228927857/10000000000) (imul_nn (4593799267/5000000000) (114851129/125000000) pt168.1 hd23.1 (by norm_num)) (imul_nx (-40837537/10000000000) (40837537/10000000000) pt168.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-4042087499/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240734293/625000000) := sin_encl2 _ (12037/2048) (iadd (-4042087499/10000000000) (-240734293/625000000) (imul_py (-157880949/400000000) (-1973406231/5000000000) pt168.2 hd23.1 (by norm_num)) (imul_px (-47531887/5000000000) (47531887/5000000000) pt168.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9146760997/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9228927857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-4042087499/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-240734293/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (354419477/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1832359489/10000000000) := imul_nn (354419477/2000000000) (1832359489/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-401268571/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-746239437/10000000000) := imul_px (-401268571/5000000000) (-746239437/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-3943511/125000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (103412157/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-281544039/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-460140951/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (-125225659/2500000000) (38202763/2500000000) hM hS23 (by norm_num)
  have e2 := imul_px (-6262045327/2000000000) (-6393442823/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (8151647971/2000000000) (42144268247/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1118388823/1250000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (29510193653/10000000000) := iadd (1118388823/1250000000) (29510193653/10000000000) (iadd (-31811129271/10000000000) (-6317037297/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1096384633/2500000000) (1437545119/1000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (438571843/10000000000) (68186447/625000000) hM hI23 (by norm_num)
  have f3 := icmul (-9229177133/5000000000) (-17163507051/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (11686985367/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (32395233613/10000000000) := isub (11686985367/10000000000) (32395233613/10000000000) (isub (-1369130421/2500000000) (13936879347/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-110943641/1250000000) (-21112879/250000000) hM hr23 (by norm_num)
  have u2 := imul_px (-11156167561/10000000000) (-10368647177/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-12043716689/10000000000) (-11213162337/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24622462493/10000000000) (25471854723/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (355629731/10000000000) (388728929/10000000000) hM hi23 (by norm_num)
  have hYI := isub (6058433391/2500000000) (784882031/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-386989524007/2000000000) (-966518630981/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (868408203/2000000000) (6516151429/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-354551963229/10000000000) (-342553027703/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-104589071/2000000000) (-316426/9765625) hwi hi23 (by norm_num)
  have hZ := iadd (-44384363573/1250000000) (-342877047927/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (48090747/625000000) (1193993191/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (72125431903/5000000000) (155286733291/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-154517281339/10000000000) (-28611374123/2000000000) g3 g4 (by norm_num)
  have hPR2 : (663359423/500000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (17144871927/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-22358943/156250000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (19760044837/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (663359423/500000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 23 σ t (33/64) (67/128) (56939/4096) (832759/4194304) (663359423/500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (56939/4096) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56939/4096) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp106 rp107 h1 h2
  have hx2r : (19733553656924849073/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (19733553656924849073/2048000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3514905/1048576) (3519975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (2535/1048576) (by norm_num) hx2
  have hc2r : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9769086923/10000000000) := cos_encl2 _ (3435/1024) (isub (-2444832967/2500000000) (-9769086923/10000000000) (imul_py (-4887111839/5000000000) (-9774195113/10000000000) pt171.1 hd2.1 (by norm_num)) (imul_nx (-510819/1000000000) (510819/1000000000) pt171.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044656271/5000000000) := sin_encl2 _ (3435/1024) (iadd (-42731567/200000000) (-1044656271/5000000000) (imul_py (-1056474267/5000000000) (-1056471179/5000000000) pt171.2 hd2.1 (by norm_num)) (imul_nx (-2953727/1250000000) (2953727/1250000000) pt171.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9769086923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1044656271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3420272477/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6796471293/10000000000) := imul_px (-3420272477/5000000000) (-6796471293/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1494515213/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1453559869/10000000000) := imul_px (-1494515213/10000000000) (-1453559869/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1579727523/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3203528707/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1494515213/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1453559869/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (31276942552210224071/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (31276942552210224071/2048000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2836555/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1387/512) (4021/1048576) (by norm_num) hx3
  have hc3r : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9062609977/10000000000) := cos_encl2 _ (1387/512) (isub (-9094830147/10000000000) (-9062609977/10000000000) (imul_py (-9078753439/10000000000) (-1815737337/2000000000) pt172.1 hd3.1 (by norm_num)) (imul_px (-4019177/2500000000) (4019177/2500000000) pt172.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (845443339/2000000000) := sin_encl2 _ (1387/512) (iadd (4157556833/10000000000) (845443339/2000000000) (imul_nn (4192371351/10000000000) (4192402177/10000000000) pt172.2 hd3.1 (by norm_num)) (imul_nx (-17407259/5000000000) (17407259/5000000000) pt172.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9062609977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (845443339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-129038431/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2549646899/5000000000) := imul_px (-129038431/250000000) (-2549646899/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2339348579/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (479809651/2000000000) := imul_nn (2339348579/10000000000) (479809651/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1001041097/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1895765091/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (422416683/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (472744193/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp112 rp113 h1 h2
  have hx4r : (39467107313876174781/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (39467107313876174781/2048000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (110491/262144) (112997/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (873/2048) (1253/262144) (by norm_num) hx4
  have hc4r : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (912490889/1000000000) := cos_encl2 _ (873/2048) (isub (2271319499/2500000000) (912490889/1000000000) (imul_nn (9105041437/10000000000) (9105145449/10000000000) pt173.1 hd4.1 (by norm_num)) (imul_px (-19763441/10000000000) (19763441/10000000000) pt173.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4178291331/10000000000) := sin_encl2 _ (873/2048) (iadd (4091202263/10000000000) (4178291331/10000000000) (imul_nn (206736159/500000000) (2067385207/5000000000) pt173.2 hd4.1 (by norm_num)) (imul_px (-43520917/10000000000) (43520917/10000000000) pt173.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (912490889/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4178291331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4397413427/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4464691853/10000000000) := imul_nn (4397413427/10000000000) (4464691853/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1980204433/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2044380223/10000000000) := imul_nn (1980204433/10000000000) (2044380223/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2395331233/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1284463381/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2825037799/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2989868609/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp115 rp116 h1 h2
  have hx5r : (91639785296032095813/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (91639785296032095813/4096000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1847295/524288) (1852929/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7227/2048) (2817/524288) (by norm_num) hx5
  have hc5r : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-461960833/500000000) := cos_encl2 _ (7227/2048) (isub (-2319982127/2500000000) (-461960833/500000000) (imul_py (-4629819707/5000000000) (-4629752877/5000000000) pt174.1 hd5.1 (by norm_num)) (imul_nx (-10144547/5000000000) (10144547/5000000000) pt174.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931578217/2500000000) := sin_encl2 _ (7227/2048) (iadd (-1912935741/5000000000) (-931578217/2500000000) (imul_py (-3776119429/10000000000) (-3776064921/10000000000) pt174.2 hd5.1 (by norm_num)) (imul_nx (-49752053/10000000000) (49752053/10000000000) pt174.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-461960833/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-931578217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4047048233/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-994736153/2500000000) := imul_px (-4047048233/10000000000) (-994736153/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-834245997/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1604767271/10000000000) := imul_px (-834245997/5000000000) (-1604767271/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1651717/10000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-28200357/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (231309161/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (692550669/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp118 rp119 h1 h2
  have hx6r : (102020992418323042619/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (102020992418323042619/4096000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6352179/1048576) (6364877/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12419/2048) (6349/1048576) (by norm_num) hx6
  have hc6r : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (488692009/500000000) := cos_encl2 _ (12419/2048) (isub (4873663157/5000000000) (488692009/500000000) (imul_nn (4880246893/5000000000) (2440168177/2500000000) pt175.1 hd6.1 (by norm_num)) (imul_nx (-822967/625000000) (822967/625000000) pt175.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057774271/5000000000) := sin_encl2 _ (12419/2048) (iadd (-2233787777/10000000000) (-1057774271/5000000000) (imul_py (-543672023/2500000000) (-2174648227/10000000000) pt175.2 hd6.1 (by norm_num)) (imul_px (-11819937/2000000000) (11819937/2000000000) pt175.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (488692009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057774271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (119239953/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3879995069/10000000000) := imul_nn (119239953/312500000) (3879995069/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-443381793/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-828150491/10000000000) := imul_px (-443381793/5000000000) (-828150491/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (270495187/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2469977219/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (269782219/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (556950847/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp121 rp122 h1 h2
  have hx7r : (110798177977007285881/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (110798177977007285881/4096000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (251295/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (985/512) (865/131072) (by norm_num) hx7
  have hc7r : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848860637/2500000000) := cos_encl2 _ (985/512) (isub (-140774659/400000000) (-848860637/2500000000) (imul_py (-3457442157/10000000000) (-1728683433/5000000000) pt176.1 hd7.1 (by norm_num)) (imul_px (-30962159/5000000000) (30962159/5000000000) pt176.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4703052569/5000000000) := sin_encl2 _ (985/512) (iadd (4680133267/5000000000) (4703052569/5000000000) (imul_nn (9383083669/10000000000) (9383288003/10000000000) pt176.2 hd7.1 (by norm_num)) (imul_nx (-4563427/2000000000) (4563427/2000000000) pt176.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-848860637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4703052569/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-645180177/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-613070153/5000000000) := imul_px (-645180177/5000000000) (-613070153/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (169005953/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (431088423/1250000000) := imul_nn (169005953/500000000) (431088423/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (436800571/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1243836913/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3649901279/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4005658231/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp124 rp125 h1 h2
  have hx8r : (118401321941654944039/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (118401321941654944039/4096000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1978573/524288) (1985843/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7743/2048) (3635/524288) (by norm_num) hx8
  have hc8r : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998045701/1250000000) := cos_encl2 _ (7743/2048) (isub (-201681893/250000000) (-998045701/1250000000) (imul_py (-1605183423/2000000000) (-8025724213/10000000000) pt177.1 hd8.1 (by norm_num)) (imul_nx (-8271721/2000000000) (8271721/2000000000) pt177.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5909498697/10000000000) := sin_encl2 _ (7743/2048) (iadd (-376308303/625000000) (-5909498697/10000000000) (imul_py (-298264373/500000000) (-1193028817/2000000000) pt177.2 hd8.1 (by norm_num)) (imul_nx (-13911347/2500000000) (13911347/2500000000) pt177.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-998045701/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5909498697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1380515641/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2688617813/10000000000) := imul_px (-1380515641/5000000000) (-2688617813/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-206066887/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-62185527/312500000) := imul_px (-206066887/1000000000) (-62185527/312500000) hp8 hs8 (by norm_num)
  have hS8 : (-94371507/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-14447809/100000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1589232409/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2015721367/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp127 rp128 h1 h2
  have hx9r : (31276942552223433919/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (31276942552223433919/1024000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5673997/1048576) (5689331/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11097/2048) (7667/1048576) (by norm_num) hx9
  have hc9r : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6544106031/10000000000) := cos_encl2 _ (11097/2048) (isub (1608164629/2500000000) (6544106031/10000000000) (imul_nn (129765911/200000000) (6488468997/10000000000) pt178.1 hd9.1 (by norm_num)) (imul_nx (-27818517/5000000000) (27818517/5000000000) pt178.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512308783/2000000000) := sin_encl2 _ (11097/2048) (iadd (-7656632369/10000000000) (-1512308783/2000000000) (imul_py (-1521837969/2000000000) (-7608986439/10000000000) pt178.2 hd9.1 (by norm_num)) (imul_px (-11860631/2500000000) (11860631/2500000000) pt178.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6544106031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512308783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (203659173/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (105387537/500000000) := imul_nn (203659173/1000000000) (105387537/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-493215497/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1196999481/5000000000) := imul_px (-493215497/2000000000) (-1196999481/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (14916159/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8287123/125000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-219211269/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-75655519/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp130 rp131 h1 h2
  have hx10r : (13110689260993469029/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (13110689260993469029/409600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (621195/1048576) (637301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1229/2048) (8053/1048576) (by norm_num) hx10
  have hc10r : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8296175091/10000000000) := cos_encl2 _ (1229/2048) (isub (820919093/1000000000) (8296175091/10000000000) (imul_nn (8252561319/10000000000) (4126402351/5000000000) pt179.1 hd10.1 (by norm_num)) (imul_px (-43370389/10000000000) (43370389/10000000000) pt179.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2855305869/5000000000) := sin_encl2 _ (1229/2048) (iadd (2791841559/5000000000) (2855305869/5000000000) (imul_nn (5647064157/10000000000) (5647230699/10000000000) pt179.2 hd10.1 (by norm_num)) (imul_px (-63381039/10000000000) (63381039/10000000000) pt179.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8296175091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2855305869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (245958961/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (253077257/1000000000) := imul_nn (245958961/1000000000) (253077257/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1672950367/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (871019439/5000000000) := imul_nn (1672950367/10000000000) (871019439/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3260939/12500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (319374241/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (796105291/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1363761283/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp133 rp134 h1 h2
  have hx11r : (68266879468906547263/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (68266879468906547263/2048000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2010395/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3943/2048) (8421/1048576) (by norm_num) hx11
  have hc11r : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697878071/5000000000) := cos_encl2 _ (3943/2048) (isub (-3546498907/10000000000) (-1697878071/5000000000) (imul_py (-1735591747/5000000000) (-694214311/2000000000) pt180.1 hd11.1 (by norm_num)) (imul_px (-75315413/10000000000) (75315413/10000000000) pt180.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9406090023/10000000000) := sin_encl2 _ (3943/2048) (iadd (9350034201/10000000000) (9406090023/10000000000) (imul_nn (9377910899/10000000000) (375128533/400000000) pt180.2 hd11.1 (by norm_num)) (imul_nx (-13938349/5000000000) (13938349/5000000000) pt180.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1697878071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9406090023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-257496879/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-193580787/2000000000) := imul_px (-257496879/2500000000) (-193580787/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2665072083/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1365875973/5000000000) := imul_nn (2665072083/10000000000) (1365875973/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (394690921/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (89033539/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1730588687/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4095513229/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp136 rp137 h1 h2
  have hx12r : (141488099732225580157/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (141488099732225580157/4096000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1639477/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6421/2048) (4299/524288) (by norm_num) hx12
  have hc12r : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998943179/10000000000) := cos_encl2 _ (6421/2048) (isub (-5000159429/5000000000) (-9998943179/10000000000) (imul_py (-9999799103/10000000000) (-4999731467/5000000000) pt181.1 hd12.1 (by norm_num)) (imul_px (-103951/2000000000) (103951/2000000000) pt181.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817279/125000000) := sin_encl2 _ (6421/2048) (iadd (-9305177/5000000000) (1817279/125000000) (imul_nn (63384917/10000000000) (63387049/10000000000) pt181.2 hd12.1 (by norm_num)) (imul_nx (-81995271/10000000000) (81995271/10000000000) pt181.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9998943179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1817279/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2776906221/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2723139597/10000000000) := imul_px (-2776906221/10000000000) (-2723139597/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-5167757/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2018501/500000000) := imul_px (-5167757/10000000000) (2018501/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1198142537/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-248650561/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3456009617/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4135883249/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp139 rp140 h1 h2
  have hx13r : (146045651464449046461/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (146045651464449046461/4096000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1111341/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (2175/512) (2259/262144) (by norm_num) hx13
  have hc13r : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4401130763/10000000000) := cos_encl2 _ (2175/512) (isub (-4555396237/10000000000) (-4401130763/10000000000) (imul_py (-4478346641/10000000000) (-4478180359/10000000000) pt182.1 hd13.1 (by norm_num)) (imul_nx (-19262399/2500000000) (19262399/2500000000) pt182.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-556390011/625000000) := sin_encl2 _ (2175/512) (iadd (-8979755581/10000000000) (-556390011/625000000) (imul_py (-8941163871/10000000000) (-4470415943/5000000000) pt182.2 hd13.1 (by norm_num)) (imul_nx (-3859171/1000000000) (3859171/1000000000) pt182.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4401130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-556390011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-60690309/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-229886959/2000000000) := imul_px (-60690309/500000000) (-229886959/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2392696979/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-116249041/500000000) := imul_px (-2392696979/10000000000) (-116249041/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2411948717/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1646735917/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (531656319/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1810902429/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp142 rp143 h1 h2
  have hx14r : (1878316066136372081/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (1878316066136372081/51200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2762961/524288) (2772271/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10811/2048) (4655/524288) (by norm_num) hx14
  have hc14r : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (170033239/312500000) := cos_encl2 _ (10811/2048) (isub (1322752537/2500000000) (170033239/312500000) (imul_nn (2682965571/5000000000) (2683071327/5000000000) pt183.1 hd14.1 (by norm_num)) (imul_nx (-37460497/5000000000) (37460497/5000000000) pt183.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4195149823/5000000000) := sin_encl2 _ (10811/2048) (iadd (-2121480269/2500000000) (-4195149823/5000000000) (imul_py (-4219138331/5000000000) (-421897203/500000000) pt183.2 hd14.1 (by norm_num)) (imul_px (-23822207/5000000000) (23822207/5000000000) pt183.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (170033239/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4195149823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1329266163/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1395442161/10000000000) := imul_nn (1329266163/10000000000) (1395442161/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1088170697/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1053951997/5000000000) := imul_px (-1088170697/5000000000) (-1053951997/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-541341277/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-62823439/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-278257189/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-59400313/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp145 rp146 h1 h2
  have hx15r : (154193670400505269469/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (154193670400505269469/4096000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3265641/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12775/2048) (4759/524288) (by norm_num) hx15
  have hc15r : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249227291/1250000000) := cos_encl2 _ (12775/2048) (isub (9985169023/10000000000) (1249227291/1250000000) (imul_nn (312165247/312500000) (9989699447/10000000000) pt184.1 hd15.1 (by norm_num)) (imul_nx (-4118881/10000000000) (4118881/10000000000) pt184.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363071601/10000000000) := sin_encl2 _ (12775/2048) (iadd (-272222371/5000000000) (-363071601/10000000000) (imul_py (-453767519/10000000000) (-56718603/1250000000) pt184.2 hd15.1 (by norm_num)) (imul_px (-90677223/10000000000) (90677223/10000000000) pt184.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1249227291/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363071601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2419607359/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (494697467/2000000000) := imul_nn (2419607359/10000000000) (494697467/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-134751017/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-43989777/5000000000) := imul_px (-134751017/10000000000) (-43989777/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (267384961/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2222193579/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1247779773/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-384981119/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp148 rp149 h1 h2
  have hx16r : (78934214627778712319/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (78934214627778712319/2048000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (883773/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1745/2048) (9667/1048576) (by norm_num) hx16
  have hc16r : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6653796923/10000000000) := cos_encl2 _ (1745/2048) (isub (6514744209/10000000000) (6653796923/10000000000) (imul_nn (3292065329/5000000000) (3292205237/5000000000) pt185.1 hd16.1 (by norm_num)) (imul_px (-69386449/10000000000) (69386449/10000000000) pt185.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1896756463/2500000000) := sin_encl2 _ (1745/2048) (iadd (3732650207/5000000000) (1896756463/2500000000) (imul_nn (7526003211/10000000000) (1505264611/2000000000) pt185.2 hd16.1 (by norm_num)) (imul_px (-60702797/10000000000) (60702797/10000000000) pt185.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6653796923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1896756463/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1526214409/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (398231381/2500000000) := imul_nn (1526214409/10000000000) (398231381/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (874450991/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (908170723/5000000000) := imul_nn (874450991/5000000000) (908170723/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1431569607/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3815119103/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (501122209/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1431360327/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp151 rp152 h1 h2
  have hx17r : (40330083649290840041/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (40330083649290840041/1024000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1767617/1048576) (1787711/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (217/128) (10047/1048576) (by norm_num) hx17
  have hc17r : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146815817/10000000000) := cos_encl2 _ (217/128) (isub (-41781891/312500000) (-1146815817/10000000000) (imul_py (-124194667/1000000000) (-1241889659/10000000000) pt186.1 hd17.1 (by norm_num)) (imul_px (-47536921/5000000000) (47536921/5000000000) pt186.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986895703/2000000000) := sin_encl2 _ (217/128) (iadd (9910223447/10000000000) (1986895703/2000000000) (imul_nn (9922123241/10000000000) (9922578721/10000000000) pt186.2 hd17.1 (by norm_num)) (imul_nx (-5949897/5000000000) (5949897/5000000000) pt186.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1146815817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1986895703/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-310233059/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-52054733/2000000000) := imul_px (-310233059/10000000000) (-52054733/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2249158189/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (115256409/500000000) := imul_nn (2249158189/10000000000) (115256409/500000000) hp17 hs17 (by norm_num)
  have hS17 : (510581231/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1777422719/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1375140199/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3736488507/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp154 rp155 h1 h2
  have hx18r : (20571859690349519917/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4116322939009097999/102400000000000000) := imul_nn (20571859690349519917/512000000000000000) (4116322939009097999/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (650151/262144) (655193/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (5099/2048) (2521/262144) (by norm_num) hx18
  have hc18r : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1972735133/2500000000) := cos_encl2 _ (5099/2048) (isub (-8007990441/10000000000) (-1972735133/2500000000) (imul_py (-7949649291/10000000000) (-3974640841/5000000000) pt187.1 hd18.1 (by norm_num)) (imul_px (-1166823/200000000) (1166823/200000000) pt187.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1228600899/2000000000) := sin_encl2 _ (5099/2048) (iadd (1497455691/2500000000) (1228600899/2000000000) (imul_nn (1516568341/2500000000) (1213310779/2000000000) pt187.2 hd18.1 (by norm_num)) (imul_nx (-382253/50000000) (382253/50000000) pt187.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1972735133/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1228600899/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-451038873/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-217260989/1250000000) := imul_px (-451038873/2500000000) (-217260989/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (1319340641/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1383984581/10000000000) := imul_nn (1319340641/10000000000) (1383984581/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (748750663/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (908378763/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4069621039/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5000462/9765625) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp157 rp158 h1 h2
  have hx19r : (167653411034704347561/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10483306930452903911/256000000000000000) := imul_nn (167653411034704347561/4096000000000000000) (10483306930452903911/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (847221/262144) (852363/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6639/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9939655023/10000000000) := cos_encl2 _ (6639/2048) (isub (-4979868429/5000000000) (-9939655023/10000000000) (imul_py (-9949935209/10000000000) (-310920521/312500000) pt188.1 hd19.1 (by norm_num)) (imul_nx (-9801649/10000000000) (9801649/10000000000) pt188.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90176157/1000000000) := sin_encl2 _ (6639/2048) (iadd (-1096979341/10000000000) (-90176157/1000000000) (imul_py (-999394489/10000000000) (-499673211/5000000000) pt188.2 hd19.1 (by norm_num)) (imul_nx (-24396213/2500000000) (24396213/2500000000) pt188.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9939655023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-90176157/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2182181299/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-6650793/31250000) := imul_px (-2182181299/10000000000) (-6650793/31250000) hp19 hc19 (by norm_num)
  have hi19 : (-240348499/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-193082903/10000000000) := imul_px (-240348499/10000000000) (-193082903/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-358357659/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-155748117/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (191463627/500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (985478037/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp160 rp161 h1 h2
  have hx20r : (170573999923837057011/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85327442347663846421/2048000000000000000) := imul_nn (170573999923837057011/4096000000000000000) (85327442347663846421/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4136101/1048576) (4157275/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8099/2048) (10587/1048576) (by norm_num) hx20
  have hc20r : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3399779229/5000000000) := cos_encl2 _ (8099/2048) (isub (-1736645367/2500000000) (-3399779229/5000000000) (imul_py (-6873245129/10000000000) (-6872894797/10000000000) pt189.1 hd20.1 (by norm_num)) (imul_nx (-73336339/10000000000) (73336339/10000000000) pt189.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7193738473/10000000000) := sin_encl2 _ (8099/2048) (iadd (-293316033/400000000) (-7193738473/10000000000) (imul_py (-7263504761/10000000000) (-7263134537/10000000000) pt189.2 hd20.1 (by norm_num)) (imul_nx (-2168627/312500000) (2168627/312500000) pt189.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3399779229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7193738473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-18528397/125000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-708667429/5000000000) := imul_px (-18528397/125000000) (-708667429/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-12224259/78125000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1499499763/10000000000) := imul_px (-12224259/78125000) (-1499499763/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-728925599/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-432207773/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (566141847/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1713945211/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp163 rp164 h1 h2
  have hx21r : (173352063081480345659/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (541982078710636291/12800000000000000) := imul_nn (173352063081480345659/4096000000000000000) (541982078710636291/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4847739/1048576) (4868997/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9489/2048) (10629/1048576) (by norm_num) hx21
  have hc21r : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-688967983/10000000000) := cos_encl2 _ (9489/2048) (isub (-111388369/1250000000) (-688967983/10000000000) (imul_py (-790057763/10000000000) (-197504293/2500000000) pt190.1 hd21.1 (by norm_num)) (imul_nx (-101049189/10000000000) (101049189/10000000000) pt190.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9960220931/10000000000) := sin_encl2 _ (9489/2048) (iadd (-4988375043/5000000000) (-9960220931/10000000000) (imul_py (-9968741583/10000000000) (-4984114717/5000000000) pt190.2 hd21.1 (by norm_num)) (imul_nx (-8008503/10000000000) (8008503/10000000000) pt190.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-688967983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9960220931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-37084359/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-17498851/1250000000) := imul_px (-37084359/2000000000) (-17498851/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-2075965069/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2023808671/10000000000) := imul_px (-2075965069/10000000000) (-2023808671/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3101124191/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-18688219/100000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (188602319/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1404081751/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp166 rp167 h1 h2
  have hx22r : (176000866251715461247/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88042162199030463879/2048000000000000000) := imul_nn (176000866251715461247/4096000000000000000) (88042162199030463879/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5525833/1048576) (5547703/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5407/1024) (10935/1048576) (by norm_num) hx22
  have hc22r : (5290289287/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1366603387/2500000000) := cos_encl2 _ (5407/1024) (isub (5290289287/10000000000) (1366603387/2500000000) (imul_nn (2689102593/5000000000) (5378497649/10000000000) pt191.1 hd22.1 (by norm_num)) (imul_nx (-87915899/10000000000) (87915899/10000000000) pt191.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-848649633/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4186929679/5000000000) := sin_encl2 _ (5407/1024) (iadd (-848649633/1000000000) (-4186929679/5000000000) (imul_py (-8430407051/10000000000) (-8429948637/10000000000) pt191.2 hd22.1 (by norm_num)) (imul_px (-56089279/10000000000) (56089279/10000000000) pt191.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5290289287/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1366603387/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-848649633/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4186929679/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1049070693/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1110493627/10000000000) := imul_nn (1049070693/10000000000) (1110493627/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-862009433/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-830273163/5000000000) := imul_px (-862009433/5000000000) (-830273163/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1026026749/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-758328273/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1535416547/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-10258583/400000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp169 rp170 h1 h2
  have hx23r : (89265952580368060717/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89308281752335528701/2048000000000000000) := imul_nn (89265952580368060717/2048000000000000000) (89308281752335528701/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6173431/1048576) (6195465/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12079/2048) (11017/1048576) (by norm_num) hx23
  have hc23r : (2306776081/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4653289507/5000000000) := cos_encl2 _ (12079/2048) (isub (2306776081/2500000000) (4653289507/5000000000) (imul_nn (9266585921/10000000000) (9267097417/10000000000) pt192.1 hd23.1 (by norm_num)) (imul_nx (-39481597/10000000000) (39481597/10000000000) pt192.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-3855145291/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28595359/78125000) := sin_encl2 _ (12079/2048) (iadd (-3855145291/10000000000) (-28595359/78125000) (imul_py (-3757779327/10000000000) (-939392979/2500000000) pt192.2 hd23.1 (by norm_num)) (imul_px (-24341491/2500000000) (24341491/2500000000) pt192.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2306776081/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4653289507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-3855145291/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-28595359/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (55864473/312500000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (369555351/2000000000) := imul_nn (55864473/312500000) (369555351/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-765420661/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-141825973/2000000000) := imul_px (-765420661/10000000000) (-141825973/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-132195181/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (544724241/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-287604651/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-24139861/250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp194 rp195 h1 h2
  have hx24r : (180955207046127889939/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90520507249826095169/2048000000000000000) := imul_nn (180955207046127889939/4096000000000000000) (90520507249826095169/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (205423/1048576) (227729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (423/2048) (11153/1048576) (by norm_num) hx24
  have hc24r : (9765090851/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809269943/10000000000) := cos_encl2 _ (423/2048) (isub (9765090851/10000000000) (9809269943/10000000000) (imul_nn (9786903579/10000000000) (1957491443/2000000000) pt193.1 hd24.1 (by norm_num)) (imul_px (-2726591/1250000000) (2726591/1250000000) pt193.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (486639287/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2154878397/10000000000) := sin_encl2 _ (423/2048) (iadd (486639287/2500000000) (2154878397/10000000000) (imul_nn (205065977/1000000000) (82031031/400000000) pt193.2 hd24.1 (by norm_num)) (imul_px (-52051311/5000000000) (52051311/5000000000) pt193.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9765090851/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9809269943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (486639287/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2154878397/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1850212649/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (952654829/5000000000) := imul_nn (1850212649/10000000000) (952654829/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (184409173/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (104638537/2500000000) := imul_nn (184409173/5000000000) (104638537/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (1585822287/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (149737907/500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-966009431/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-136760073/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-58023439/400000000) (-755743433/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-13434983703/5000000000) (-760447441/1000000000) hT hI24 (by norm_num)
  have e3 := icmul (5550637947/1250000000) (2857964487/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (3216910039/2000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (37367213949/10000000000) := iadd (3216910039/2000000000) (37367213949/10000000000) (iadd (-28320553381/10000000000) (-8360217843/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11022355371/5000000000) (20825121119/5000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (260698889/10000000000) (935821637/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (553227519/625000000) (313915611/312500000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (11063589553/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (6507580609/2000000000) := isub (11063589553/10000000000) (6507580609/2000000000) (isub (4221777821/2000000000) (41389543349/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-461442183/5000000000) (-176348393/2000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (5126989209/10000000000) (2910565869/5000000000) hT hi24 (by norm_num)
  have hY := iadd (4204104843/10000000000) (4939389773/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (803751053/312500000) (26498503413/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-101368583/5000000000) (-175764993/10000000000) hM hi24 (by norm_num)
  have hYI := isub (25895798689/10000000000) (26701240579/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-968390361071/5000000000) (-1934869495033/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (543012619/1250000000) (3259620667/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-369016701533/10000000000) (-357992001387/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (40054603/2500000000) (272865551/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-368856483121/10000000000) (-89429783959/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (200937763/2500000000) (310529337/2500000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-40532380251/5000000000) (-4460096043/625000000) hw hi24 (by norm_num)
  have hZI := isub (3608264387/500000000) (1646137557/200000000) g3 g4 (by norm_num)
  have hPR2 : (1233410363/1000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (8505770299/2500000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1018228411/5000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (1242236967/625000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1233410363/1000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 24 σ t (33/64) (67/128) (28483/2048) (3258733/16777216) (1233410363/1000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (56939/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (56939/4096) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp196 rp197 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19733553656976663563/2048000000000000000) := imul_nn (1232762260624206399/128000000000000000) (19733553656976663563/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1757637/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6861/2048) (1221/524288) (by norm_num) hx2
  have hc2r : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889283723/5000000000) := cos_encl2 _ (6861/2048) (isub (-2447058849/2500000000) (-4889283723/5000000000) (imul_py (-9783414687/10000000000) (-1956677631/2000000000) pt105.1 hd2.1 (by norm_num)) (imul_nx (-4820709/10000000000) (4820709/10000000000) pt105.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511796299/2500000000) := sin_encl2 _ (6861/2048) (iadd (-2092759467/10000000000) (-511796299/2500000000) (imul_py (-2069975139/10000000000) (-517492381/2500000000) pt105.2 hd2.1 (by norm_num)) (imul_nx (-2848041/1250000000) (2848041/1250000000) pt105.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4889283723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-511796299/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3404898017/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3383163299/5000000000) := imul_px (-3404898017/5000000000) (-3383163299/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1455958561/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-283311921/2000000000) := imul_px (-1455958561/10000000000) (-283311921/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1595101983/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1616836701/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1455958561/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-283311921/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp198 rp199 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62553885104524134061/4096000000000000000) := imul_nn (1953881955394576073/128000000000000000) (62553885104524134061/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (709353/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2767/1024) (1001/262144) (by norm_num) hx3
  have hc3r : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2258392803/2500000000) := cos_encl2 _ (2767/1024) (isub (-2266531971/2500000000) (-2258392803/2500000000) (imul_py (-4524941269/5000000000) (-4524908279/5000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-8122673/5000000000) (8122673/5000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2144461307/5000000000) := sin_encl2 _ (2767/1024) (iadd (2109888713/5000000000) (2144461307/5000000000) (imul_nn (4254334511/10000000000) (4254365529/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_nx (-6911417/2000000000) (6911417/2000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2258392803/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2144461307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1020255187/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2519757247/5000000000) := imul_px (-1020255187/2000000000) (-2519757247/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (147129171/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (48265319/200000000) := imul_nn (147129171/625000000) (48265319/200000000) hp3 hs3 (by norm_num)
  have hS3 : (-1911071969/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-451460273/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (35924327/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (199341269/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp200 rp201 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3946710731392804621/204800000000000000) := imul_nn (2465524521250066803/128000000000000000) (3946710731392804621/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (221057/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (427/1024) (2433/524288) (by norm_num) hx4
  have hc4r : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832381533/2000000000) := cos_encl2 _ (427/1024) (isub (9124219389/10000000000) (1832381533/2000000000) (imul_nn (4571507151/5000000000) (571444547/625000000) pt111.1 hd4.1 (by norm_num)) (imul_px (-18794913/10000000000) (18794913/10000000000) pt111.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (511568933/1250000000) := sin_encl2 _ (427/1024) (iadd (4007649173/10000000000) (511568933/1250000000) (imul_nn (4050078513/10000000000) (1012530531/2500000000) pt111.2 hd4.1 (by norm_num)) (imul_px (-2121467/500000000) (2121467/500000000) pt111.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832381533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (511568933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1092172457/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4434506089/10000000000) := imul_nn (1092172457/2500000000) (4434506089/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (191886839/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1980858687/10000000000) := imul_nn (191886839/1000000000) (1980858687/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2457617859/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2628664997/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (563395313/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (372195629/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp202 rp203 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9163978529613589561/409600000000000000) := imul_nn (5724770654524775019/256000000000000000) (9163978529613589561/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841661/524288) (1847299/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7205/2048) (2819/524288) (by norm_num) hx5
  have hc5r : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9279766223/10000000000) := cos_encl2 _ (7205/2048) (isub (-4659717839/5000000000) (-9279766223/10000000000) (imul_py (-1859933633/2000000000) (-1162441717/1250000000) pt114.1 hd5.1 (by norm_num)) (imul_nx (-19767513/10000000000) (19767513/10000000000) pt114.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1813189471/5000000000) := sin_encl2 _ (7205/2048) (iadd (-3726437293/10000000000) (-1813189471/5000000000) (imul_py (-367643469/1000000000) (-735276309/2000000000) pt114.2 hd5.1 (by norm_num)) (imul_nx (-50002603/10000000000) (50002603/10000000000) pt114.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9279766223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1813189471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-401349437/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3946472197/10000000000) := imul_px (-401349437/1000000000) (-3946472197/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1604821967/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-154221597/1000000000) := imul_px (-1604821967/10000000000) (-154221597/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1555876511/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1647259/12500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (606077299/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (717674531/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp204 rp205 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20404198483685379871/819200000000000000) := imul_nn (6373288432040869397/256000000000000000) (20404198483685379871/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6352685/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12395/2048) (6445/1048576) (by norm_num) hx6
  have hc6r : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218573393/1250000000) := cos_encl2 _ (12395/2048) (isub (4860132949/5000000000) (1218573393/1250000000) (imul_nn (9734334581/10000000000) (9734518461/10000000000) pt117.1 hd6.1 (by norm_num)) (imul_nx (-14068683/10000000000) (14068683/10000000000) pt117.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229043251/10000000000) := sin_encl2 _ (12395/2048) (iadd (-2348751581/10000000000) (-2229043251/10000000000) (imul_py (-457783807/2000000000) (-2288875797/10000000000) pt117.2 hd6.1 (by norm_num)) (imul_px (-29916273/5000000000) (29916273/5000000000) pt117.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1218573393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2229043251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1876096377/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (763234993/2000000000) := imul_nn (1876096377/5000000000) (763234993/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-459720309/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-430224853/5000000000) := imul_px (-459720309/5000000000) (-430224853/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2196316243/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (499673553/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (14635699/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (143724839/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp206 rp207 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27699544494277799889/1024000000000000000) := imul_nn (6921602400186426103/256000000000000000) (27699544494277799889/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998593/524288) (1005375/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/1024) (3391/524288) (by norm_num) hx7
  have hc7r : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163850237/500000000) := cos_encl2 _ (1957/1024) (isub (-27192091/80000000) (-163850237/500000000) (imul_py (-417255371/1250000000) (-3337973147/10000000000) pt120.1 hd7.1 (by norm_num)) (imul_px (-60968407/10000000000) (60968407/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1889602769/2000000000) := sin_encl2 _ (1957/1024) (iadd (9404636959/10000000000) (1889602769/2000000000) (imul_nn (4713113409/5000000000) (4713211993/5000000000) pt120.2 hd7.1 (by norm_num)) (imul_nx (-21589859/10000000000) (21589859/10000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-163850237/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1889602769/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-153428759/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-291379191/2500000000) := imul_px (-153428759/1250000000) (-291379191/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (334490271/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (170590431/500000000) := imul_nn (334490271/1000000000) (170590431/500000000) hp7 hs7 (by norm_num)
  have hS7 : (968886171/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1332851001/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (363761669/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (498338497/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp208 rp209 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118401321941758914653/4096000000000000000) := imul_nn (7396573563751850857/256000000000000000) (118401321941758914653/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3957387/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7715/2048) (7307/1048576) (by norm_num) hx8
  have hc8r : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504107733/625000000) := cos_encl2 _ (7715/2048) (isub (-8147521733/10000000000) (-504107733/625000000) (imul_py (-8106721147/10000000000) (-4053262157/5000000000) pt123.1 hd8.1 (by norm_num)) (imul_nx (-20400293/5000000000) (20400293/5000000000) pt123.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899185101/5000000000) := sin_encl2 _ (7715/2048) (iadd (-5911495707/10000000000) (-2899185101/5000000000) (imul_py (-1171000807/2000000000) (-2927430937/5000000000) pt123.2 hd8.1 (by norm_num)) (imul_nx (-7061459/1250000000) (7061459/1250000000) pt123.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-504107733/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899185101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-274356067/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-668061757/2500000000) := imul_px (-274356067/1000000000) (-668061757/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1990611091/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-30016443/156250000) := imul_px (-1990611091/10000000000) (-30016443/156250000) hp8 hs8 (by norm_num)
  have hS8 : (-1774674499/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1339396027/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1647005599/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (258206953/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp210 rp211 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125107770208997763229/4096000000000000000) := imul_nn (1953881955395401297/64000000000000000) (125107770208997763229/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2829301/524288) (2837003/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11067/2048) (3851/524288) (by norm_num) hx9
  have hc9r : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286579449/2000000000) := cos_encl2 _ (11067/2048) (isub (3159779489/5000000000) (1286579449/2000000000) (imul_nn (6376142107/10000000000) (1594078529/2500000000) pt126.1 hd9.1 (by norm_num)) (imul_nx (-56583129/10000000000) (56583129/10000000000) pt126.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3828186453/5000000000) := sin_encl2 _ (11067/2048) (iadd (-1550050263/2000000000) (-3828186453/5000000000) (imul_py (-1540683203/2000000000) (-3851604103/5000000000) pt126.2 hd9.1 (by norm_num)) (imul_px (-468353/100000000) (468353/100000000) pt126.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286579449/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3828186453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (78669281/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2036669231/10000000000) := imul_nn (78669281/400000000) (2036669231/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-613436597/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1191383279/5000000000) := imul_px (-613436597/2500000000) (-1191383279/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (96028763/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (174318301/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-806740789/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-158555467/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp212 rp213 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65553446305019387391/2048000000000000000) := imul_nn (819029517577649227/25600000000000000) (65553446305019387391/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (605367/1048576) (621385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (599/1024) (8009/1048576) (by norm_num) hx10
  have hc10r : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189755467/5000000000) := cos_encl2 _ (599/1024) (isub (4147459491/5000000000) (4189755467/5000000000) (imul_nn (104213667/125000000) (2084334139/2500000000) pt129.1 hd10.1 (by norm_num)) (imul_px (-21087189/5000000000) (21087189/5000000000) pt129.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5585348541/10000000000) := sin_encl2 _ (599/1024) (iadd (682228337/1250000000) (5585348541/10000000000) (imul_nn (2760753543/5000000000) (5521668151/10000000000) pt129.2 hd10.1 (by norm_num)) (imul_px (-6368039/1000000000) (6368039/1000000000) pt129.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189755467/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5585348541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1220483447/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (627655597/2500000000) := imul_nn (1220483447/5000000000) (627655597/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (321217707/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1673451017/10000000000) := imul_nn (321217707/2000000000) (1673451017/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (131651221/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (400986949/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (399673873/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1356340083/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp214 rp215 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136533758937917235957/4096000000000000000) := imul_nn (4264656742670236369/128000000000000000) (136533758937917235957/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994077/1048576) (2010787/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3911/2048) (8355/1048576) (by norm_num) hx11
  have hc11r : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3248977481/10000000000) := cos_encl2 _ (3911/2048) (isub (-3399379299/10000000000) (-3248977481/10000000000) (imul_py (-3324231153/10000000000) (-3324125627/10000000000) pt132.1 hd11.1 (by norm_num)) (imul_px (-37574073/5000000000) (37574073/5000000000) pt132.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9457790887/10000000000) := sin_encl2 _ (3911/2048) (iadd (9404516887/10000000000) (9457790887/10000000000) (imul_nn (294718881/312500000) (4715651791/5000000000) pt132.2 hd11.1 (by norm_num)) (imul_nx (-5297461/2000000000) (5297461/2000000000) pt132.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3248977481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9457790887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-968937669/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-454440057/5000000000) := imul_px (-968937669/10000000000) (-454440057/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2630851839/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1347894579/5000000000) := imul_nn (2630851839/10000000000) (1347894579/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1664086751/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1149507739/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (686039917/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4052129241/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp216 rp217 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141488099732329778527/4096000000000000000) := imul_nn (8838812953292583091/256000000000000000) (141488099732329778527/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630657/524288) (1639487/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6387/2048) (4415/524288) (by norm_num) hx12
  have hc12r : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999016547/2000000000) := cos_encl2 _ (6387/2048) (isub (-9999300449/10000000000) (-1999016547/2000000000) (imul_py (-9997368827/10000000000) (-9997014357/10000000000) pt135.1 hd12.1 (by norm_num)) (imul_px (-965811/5000000000) (965811/5000000000) pt135.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62714053/2000000000) := sin_encl2 _ (6387/2048) (iadd (72593779/5000000000) (62714053/2000000000) (imul_nn (57343711/2500000000) (229382979/10000000000) pt135.2 hd12.1 (by norm_num)) (imul_nx (-42093643/5000000000) (42093643/5000000000) pt135.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1999016547/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (62714053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1361619939/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-10428723/39062500) := imul_px (-1361619939/5000000000) (-10428723/39062500) hp12 hc12 (by norm_num)
  have hi12 : (19390281/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2134967/250000000) := imul_nn (19390281/5000000000) (2134967/250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1059153127/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-37073761/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3468980147/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4137527921/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp218 rp219 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14604565146455330177/409600000000000000) := imul_nn (9123524864487350643/256000000000000000) (14604565146455330177/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4446017/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4333/1024) (9025/1048576) (by norm_num) hx13
  have hc13r : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-284355207/625000000) := cos_encl2 _ (4333/1024) (isub (-2351232653/5000000000) (-284355207/625000000) (imul_py (-925231997/2000000000) (-4625988633/10000000000) pt138.1 hd13.1 (by norm_num)) (imul_nx (-76305321/10000000000) (76305321/10000000000) pt138.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412721147/5000000000) := sin_encl2 _ (4333/1024) (iadd (-2226351141/2500000000) (-4412721147/5000000000) (imul_py (-4432793809/5000000000) (-221631481/250000000) pt138.2 hd13.1 (by norm_num)) (imul_nx (-19908473/5000000000) (19908473/5000000000) pt138.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-284355207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4412721147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-307033789/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1164658373/10000000000) := imul_px (-307033789/2500000000) (-1164658373/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-290726239/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-451839153/2000000000) := imul_px (-290726239/1250000000) (-451839153/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2287288283/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1535395983/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (228634047/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (469583039/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp220 rp221 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18783160661376759841/512000000000000000) := imul_nn (117339086517976703/3200000000000000) (18783160661376759841/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2753833/524288) (2762967/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10775/2048) (4567/524288) (by norm_num) hx14
  have hc14r : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058261423/2000000000) := cos_encl2 _ (10775/2048) (isub (5142479331/10000000000) (1058261423/2000000000) (imul_nn (5216794257/10000000000) (5216992189/10000000000) pt141.1 hd14.1 (by norm_num)) (imul_nx (-37157463/5000000000) (37157463/5000000000) pt141.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8485526721/10000000000) := sin_encl2 _ (10775/2048) (iadd (-4288369693/5000000000) (-8485526721/10000000000) (imul_py (-8531294891/10000000000) (-533185701/625000000) pt141.2 hd14.1 (by norm_num)) (imul_px (-9088899/2000000000) (9088899/2000000000) pt141.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1058261423/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8485526721/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (316396569/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1329342349/10000000000) := imul_nn (316396569/2500000000) (1329342349/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2154746007/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2088324613/10000000000) := imul_px (-2154746007/10000000000) (-2088324613/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1021702007/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-103026817/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-252893943/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-209992457/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp222 rp223 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602319025002381401/16000000000000000) := imul_nn (9632534565317220947/256000000000000000) (602319025002381401/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6531865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12739/2048) (9497/1048576) (by norm_num) hx15
  have hc15r : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (199717593/200000000) := cos_encl2 _ (12739/2048) (isub (9974071321/10000000000) (199717593/200000000) (imul_nn (155933919/156250000) (1996036031/2000000000) pt144.1 hd15.1 (by norm_num)) (imul_nx (-1139899/2000000000) (1139899/2000000000) pt144.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107774361/2000000000) := sin_encl2 _ (12739/2048) (iadd (-719679499/10000000000) (-107774361/2000000000) (imul_py (-314644279/5000000000) (-314631373/5000000000) pt144.2 hd15.1 (by norm_num)) (imul_px (-90390941/10000000000) (90390941/10000000000) pt144.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (199717593/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-107774361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2366321373/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (483956507/2000000000) := imul_nn (2366321373/10000000000) (483956507/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-87196519/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-63922937/5000000000) := imul_px (-87196519/5000000000) (-63922937/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (672309683/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2213728901/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-118596881/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-337838331/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp224 rp225 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39467107313915462691/1024000000000000000) := imul_nn (4931049042501780497/128000000000000000) (39467107313915462691/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864765/1048576) (884227/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (427/512) (9731/1048576) (by norm_num) hx16
  have hc16r : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (848504087/1250000000) := cos_encl2 _ (427/512) (isub (1662570569/2500000000) (848504087/1250000000) (imul_nn (1343802563/2000000000) (6719302157/10000000000) pt147.1 hd16.1 (by norm_num)) (imul_px (-68730539/10000000000) (68730539/10000000000) pt147.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7468501147/10000000000) := sin_encl2 _ (427/512) (iadd (7343469229/10000000000) (7468501147/10000000000) (imul_nn (7405825729/10000000000) (7406144647/10000000000) pt147.2 hd16.1 (by norm_num)) (imul_px (-124713/20000000) (124713/20000000) pt147.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (848504087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7468501147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1524582853/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1590239949/10000000000) := imul_nn (1524582853/10000000000) (1590239949/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (33669931/200000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (54676689/312500000) := imul_nn (33669931/200000000) (54676689/312500000) hp16 hs16 (by norm_num)
  have hS16 : (2869202219/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (76079377/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (24876387/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1411815717/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp226 rp227 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161320334597267843229/4096000000000000000) := imul_nn (2519434966201154183/64000000000000000) (161320334597267843229/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873881/524288) (883815/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3433/2048) (4967/524288) (by norm_num) hx17
  have hc17r : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-479259387/5000000000) := cos_encl2 _ (3433/2048) (isub (-35843409/312500000) (-479259387/5000000000) (imul_py (-526388777/5000000000) (-263182577/2500000000) pt150.1 hd17.1 (by norm_num)) (imul_px (-47105767/5000000000) (47105767/5000000000) pt150.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954402367/10000000000) := sin_encl2 _ (3433/2048) (iadd (1986801697/2000000000) (9954402367/10000000000) (imul_nn (994398229/1000000000) (4972214281/5000000000) pt150.2 hd17.1 (by norm_num)) (imul_nx (-1994761/2000000000) (1994761/2000000000) pt150.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-479259387/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9954402367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-260313333/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-21277683/1000000000) := imul_px (-260313333/10000000000) (-21277683/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (2205201291/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2259187709/10000000000) := imul_nn (2205201291/10000000000) (2259187709/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1304444443/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (179559601/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2702729031/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1835501713/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp228 rp229 h1 h2
  have hx18r : (1285131542854163971/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8228743876145034967/204800000000000000) := imul_nn (1285131542854163971/32000000000000000) (8228743876145034967/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2580647/1048576) (2600793/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1265/512) (10073/1048576) (by norm_num) hx18
  have hc18r : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7772607187/10000000000) := cos_encl2 _ (1265/512) (isub (-315696433/400000000) (-7772607187/10000000000) (imul_py (-7832689711/10000000000) (-7832328301/10000000000) pt153.1 hd18.1 (by norm_num)) (imul_px (-29860557/5000000000) (29860557/5000000000) pt153.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (314603669/500000000) := sin_encl2 _ (1265/512) (iadd (6141299229/10000000000) (314603669/500000000) (imul_nn (3108271439/5000000000) (6216829731/10000000000) pt153.2 hd18.1 (by norm_num)) (imul_nx (-75243649/10000000000) (75243649/10000000000) pt153.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7772607187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (314603669/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1738414117/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-334759477/2000000000) := imul_px (-1738414117/10000000000) (-334759477/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (661251131/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (692958681/5000000000) := imul_nn (661251131/5000000000) (692958681/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (870474769/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (383478927/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4025231293/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1264230197/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp230 rp231 h1 h2
  have hx19r : (10473369448891679943/256000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20956676379351118063/512000000000000000) := imul_nn (10473369448891679943/256000000000000000) (20956676379351118063/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1684239/524288) (1694449/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6599/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4979622999/5000000000) := cos_encl2 _ (6599/2048) (isub (-9975392797/10000000000) (-4979622999/5000000000) (imul_py (-9967555653/10000000000) (-4983541571/5000000000) pt156.1 hd19.1 (by norm_num)) (imul_nx (-979643/1250000000) (979643/1250000000) pt156.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141557833/2000000000) := sin_encl2 _ (6599/2048) (iadd (-225483949/2500000000) (-141557833/2000000000) (imul_py (-804881559/10000000000) (-402421701/5000000000) pt156.2 hd19.1 (by norm_num)) (imul_nx (-97054237/10000000000) (97054237/10000000000) pt156.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4979622999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-141557833/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-427181763/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-260494343/1250000000) := imul_px (-427181763/2000000000) (-260494343/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-96560239/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-3702591/250000000) := imul_px (-96560239/5000000000) (-3702591/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-632717023/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-166560109/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (766422163/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1227204287/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp232 rp233 h1 h2
  have hx20r : (10655819697028195293/256000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170573999923941710893/4096000000000000000) := imul_nn (10655819697028195293/256000000000000000) (170573999923941710893/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4115847/1048576) (4136569/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8059/2048) (10361/1048576) (by norm_num) hx20
  have hc20r : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-54242323/78125000) := cos_encl2 _ (8059/2048) (isub (-3542110641/5000000000) (-54242323/78125000) (imul_py (-7013790511/10000000000) (-1402689623/2000000000) pt159.1 hd20.1 (by norm_num)) (imul_nx (-70430771/10000000000) (70430771/10000000000) pt159.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14116467/20000000) := sin_encl2 _ (8059/2048) (iadd (-7197188269/10000000000) (-14116467/20000000) (imul_py (-7127884867/10000000000) (-3563768451/5000000000) pt159.2 hd20.1 (by norm_num)) (imul_nx (-34651701/5000000000) (34651701/5000000000) pt159.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-54242323/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-14116467/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-29533471/200000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1413760067/10000000000) := imul_px (-29533471/200000000) (-1413760067/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1500221003/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-35930519/250000000) := imul_px (-1500221003/10000000000) (-35930519/250000000) hp20 hs20 (by norm_num)
  have hS20 : (-685526899/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-98770011/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (582972453/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (867899097/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp234 rp235 h1 h2
  have hx21r : (10829366310978864917/256000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1083450394259906603/25600000000000000) := imul_nn (10829366310978864917/256000000000000000) (1083450394259906603/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (603337/131072) (606007/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (1181/256) (1335/131072) (by norm_num) hx21
  have hc21r : (-1090808263/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-177610343/2000000000) := cos_encl2 _ (1181/256) (isub (-1090808263/10000000000) (-177610343/2000000000) (imul_py (-989455651/10000000000) (-989404327/10000000000) pt162.1 hd21.1 (by norm_num)) (imul_nx (-25338153/2500000000) (25338153/2500000000) pt162.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9961006321/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940334479/10000000000) := sin_encl2 _ (1181/256) (iadd (-9961006321/10000000000) (-9940334479/10000000000) (imul_py (-2487732119/2500000000) (-2487603081/2500000000) pt162.2 hd21.1 (by norm_num)) (imul_nx (-2015569/2000000000) (2015569/2000000000) pt162.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1090808263/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-177610343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9961006321/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9940334479/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-221640713/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-176201229/10000000000) := imul_px (-221640713/10000000000) (-176201229/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2023971223/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-986147049/5000000000) := imul_px (-2023971223/10000000000) (-986147049/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2963748309/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-351304281/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (307918589/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (149930229/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp236 rp237 h1 h2
  have hx22r : (10994838006592175761/256000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176000866251820229007/4096000000000000000) := imul_nn (10994838006592175761/256000000000000000) (176000866251820229007/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1376117/262144) (1381515/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (2693/512) (2699/262144) (by norm_num) hx22
  have hc22r : (5116298057/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058481051/2000000000) := cos_encl2 _ (2693/512) (isub (5116298057/10000000000) (1058481051/2000000000) (imul_nn (520421373/1000000000) (2602244791/5000000000) pt165.1 hd22.1 (by norm_num)) (imul_nx (-87915673/10000000000) (87915673/10000000000) pt165.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1074064069/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848489049/1000000000) := sin_encl2 _ (2693/512) (iadd (-1074064069/1250000000) (-848489049/1000000000) (imul_py (-4269463907/5000000000) (-2134618807/2500000000) pt165.2 hd22.1 (by norm_num)) (imul_px (-26792369/5000000000) (26792369/5000000000) pt165.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5116298057/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1058481051/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1074064069/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-848489049/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (495180343/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (104949187/1000000000) := imul_nn (495180343/5000000000) (104949187/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-851954039/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-82120919/500000000) := imul_px (-851954039/5000000000) (-82120919/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-1973387623/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-141405907/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1395989489/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-14311609/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (165710047/5000000000) (47022127/500000000) hM hS22 (by norm_num)
  have e2 := imul_px (-19405821659/10000000000) (-248566373/1250000000) hT hI22 (by norm_num)
  have e3 := icmul (5446983773/2500000000) (1154441057/500000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (2713533527/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (2755091587/1250000000) := iadd (2713533527/10000000000) (2755091587/1250000000) (iadd (-3814880313/2000000000) (-262022111/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-27432304167/10000000000) (-76748781/78125000) hT hS22 (by norm_num)
  have f2 := imul_nx (67085667/10000000000) (665276241/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-9371494429/2500000000) (-903330109/250000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (502226497/625000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (27595048081/10000000000) := isub (502226497/625000000) (27595048081/10000000000) (isub (-3512197551/1250000000) (-1978185927/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-50014847/1000000000) (-464231571/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-23686235853/10000000000) (-11410316753/5000000000) hT hi22 (by norm_num)
  have hY := iadd (-24186384323/10000000000) (-23284865077/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5504239/4000000) (7294557811/5000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (153976723/2000000000) (406009347/5000000000) hM hi22 (by norm_num)
  have hYI := isub (6474289403/5000000000) (13819232007/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-967471978963/5000000000) (-1933033599853/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6513061523/10000000000) (1737640381/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-8122831811/400000000) (-191440048201/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-1480389741/10000000000) (-213943439/2000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-25568898127/1250000000) (-48127441349/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (645028007/10000000000) (911819727/10000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (63496998271/2000000000) (329696664039/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-5141431813/156250000) (-79143292907/2500000000) g3 g4 (by norm_num)
  have hPR2 : (1358115097/1000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (16702360601/5000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-24079953/2000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (19921617877/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1358115097/1000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 22 σ t (67/128) (17/32) (56939/4096) (3326947/16777216) (1358115097/1000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (56939/4096) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56939/4096) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp196 rp197 h1 h2
  have hx2r : (19733553656924849073/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (19733553656924849073/2048000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3514905/1048576) (3519975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (2535/1048576) (by norm_num) hx2
  have hc2r : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9769086923/10000000000) := cos_encl2 _ (3435/1024) (isub (-2444832967/2500000000) (-9769086923/10000000000) (imul_py (-4887111839/5000000000) (-9774195113/10000000000) pt171.1 hd2.1 (by norm_num)) (imul_nx (-510819/1000000000) (510819/1000000000) pt171.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044656271/5000000000) := sin_encl2 _ (3435/1024) (iadd (-42731567/200000000) (-1044656271/5000000000) (imul_py (-1056474267/5000000000) (-1056471179/5000000000) pt171.2 hd2.1 (by norm_num)) (imul_nx (-2953727/1250000000) (2953727/1250000000) pt171.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9769086923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1044656271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-340180087/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1351953301/2000000000) := imul_px (-340180087/500000000) (-1351953301/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-743221949/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1411826/9765625) := imul_px (-743221949/5000000000) (-1411826/9765625) hp2 hs2 (by norm_num)
  have hS2 : (159819913/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (648046699/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-743221949/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1411826/9765625) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp198 rp199 h1 h2
  have hx3r : (31276942552210224071/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (31276942552210224071/2048000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2836555/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1387/512) (4021/1048576) (by norm_num) hx3
  have hc3r : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9062609977/10000000000) := cos_encl2 _ (1387/512) (isub (-9094830147/10000000000) (-9062609977/10000000000) (imul_py (-9078753439/10000000000) (-1815737337/2000000000) pt172.1 hd3.1 (by norm_num)) (imul_px (-4019177/2500000000) (4019177/2500000000) pt172.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (845443339/2000000000) := sin_encl2 _ (1387/512) (iadd (4157556833/10000000000) (845443339/2000000000) (imul_nn (4192371351/10000000000) (4192402177/10000000000) pt172.2 hd3.1 (by norm_num)) (imul_nx (-17407259/5000000000) (17407259/5000000000) pt172.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9062609977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (845443339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5117425957/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5055714209/10000000000) := imul_px (-5117425957/10000000000) (-5055714209/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (579839009/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (297318203/1250000000) := imul_nn (579839009/2500000000) (297318203/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1921027697/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-907740357/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (416456069/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4664179/50000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp200 rp201 h1 h2
  have hx4r : (39467107313876174781/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (39467107313876174781/2048000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (110491/262144) (112997/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (873/2048) (1253/262144) (by norm_num) hx4
  have hc4r : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (912490889/1000000000) := cos_encl2 _ (873/2048) (isub (2271319499/2500000000) (912490889/1000000000) (imul_nn (9105041437/10000000000) (9105145449/10000000000) pt173.1 hd4.1 (by norm_num)) (imul_px (-19763441/10000000000) (19763441/10000000000) pt173.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4178291331/10000000000) := sin_encl2 _ (873/2048) (iadd (4091202263/10000000000) (4178291331/10000000000) (imul_nn (206736159/500000000) (2067385207/5000000000) pt173.2 hd4.1 (by norm_num)) (imul_px (-43520917/10000000000) (43520917/10000000000) pt173.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (912490889/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4178291331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4350044631/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2208299053/5000000000) := imul_nn (4350044631/10000000000) (2208299053/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (979436867/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2022358119/10000000000) := imul_nn (979436867/5000000000) (2022358119/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1214508467/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (162569837/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (174486617/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2955193919/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp202 rp203 h1 h2
  have hx5r : (91639785296032095813/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (91639785296032095813/4096000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1847295/524288) (1852929/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7227/2048) (2817/524288) (by norm_num) hx5
  have hc5r : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-461960833/500000000) := cos_encl2 _ (7227/2048) (isub (-2319982127/2500000000) (-461960833/500000000) (imul_py (-4629819707/5000000000) (-4629752877/5000000000) pt174.1 hd5.1 (by norm_num)) (imul_nx (-10144547/5000000000) (10144547/5000000000) pt174.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931578217/2500000000) := sin_encl2 _ (7227/2048) (iadd (-1912935741/5000000000) (-931578217/2500000000) (imul_py (-3776119429/10000000000) (-3776064921/10000000000) pt174.2 hd5.1 (by norm_num)) (imul_nx (-49752053/10000000000) (49752053/10000000000) pt174.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-461960833/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-931578217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3996480271/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-785845479/2000000000) := imul_px (-3996480271/10000000000) (-785845479/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-411911037/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-792357791/5000000000) := imul_px (-411911037/2500000000) (-792357791/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1567463337/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1328110003/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (286035431/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1370478337/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp204 rp205 h1 h2
  have hx6r : (102020992418323042619/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (102020992418323042619/4096000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6352179/1048576) (6364877/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12419/2048) (6349/1048576) (by norm_num) hx6
  have hc6r : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (488692009/500000000) := cos_encl2 _ (12419/2048) (isub (4873663157/5000000000) (488692009/500000000) (imul_nn (4880246893/5000000000) (2440168177/2500000000) pt175.1 hd6.1 (by norm_num)) (imul_nx (-822967/625000000) (822967/625000000) pt175.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057774271/5000000000) := sin_encl2 _ (12419/2048) (iadd (-2233787777/10000000000) (-1057774271/5000000000) (imul_py (-543672023/2500000000) (-2174648227/10000000000) pt175.2 hd6.1 (by norm_num)) (imul_px (-11819937/2000000000) (11819937/2000000000) pt175.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (488692009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057774271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (940659637/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3826060501/10000000000) := imul_nn (940659637/2500000000) (3826060501/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-874436969/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-408319381/5000000000) := imul_px (-874436969/10000000000) (-408319381/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2195175211/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1248975249/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (53940951/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22153583/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp206 rp207 h1 h2
  have hx7r : (110798177977007285881/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (110798177977007285881/4096000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (251295/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (985/512) (865/131072) (by norm_num) hx7
  have hc7r : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848860637/2500000000) := cos_encl2 _ (985/512) (isub (-140774659/400000000) (-848860637/2500000000) (imul_py (-3457442157/10000000000) (-1728683433/5000000000) pt176.1 hd7.1 (by norm_num)) (imul_px (-30962159/5000000000) (30962159/5000000000) pt176.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4703052569/5000000000) := sin_encl2 _ (985/512) (iadd (4680133267/5000000000) (4703052569/5000000000) (imul_nn (9383083669/10000000000) (9383288003/10000000000) pt176.2 hd7.1 (by norm_num)) (imul_nx (-4563427/2000000000) (4563427/2000000000) pt176.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-848860637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4703052569/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-254178393/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-603820489/5000000000) := imul_px (-254178393/2000000000) (-603820489/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3329121691/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1698337403/5000000000) := imul_nn (3329121691/10000000000) (1698337403/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (462141623/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16128869/125000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1799413223/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3950514381/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp208 rp209 h1 h2
  have hx8r : (118401321941654944039/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (118401321941654944039/4096000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1978573/524288) (1985843/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7743/2048) (3635/524288) (by norm_num) hx8
  have hc8r : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998045701/1250000000) := cos_encl2 _ (7743/2048) (isub (-201681893/250000000) (-998045701/1250000000) (imul_py (-1605183423/2000000000) (-8025724213/10000000000) pt177.1 hd8.1 (by norm_num)) (imul_nx (-8271721/2000000000) (8271721/2000000000) pt177.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5909498697/10000000000) := sin_encl2 _ (7743/2048) (iadd (-376308303/625000000) (-5909498697/10000000000) (imul_py (-298264373/500000000) (-1193028817/2000000000) pt177.2 hd8.1 (by norm_num)) (imul_nx (-13911347/2500000000) (13911347/2500000000) pt177.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-998045701/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5909498697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-135826949/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2645292349/10000000000) := imul_px (-135826949/500000000) (-2645292349/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2027462473/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-78314809/400000000) := imul_px (-2027462473/10000000000) (-78314809/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-896127867/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1354982829/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1571363973/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (498161039/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp210 rp211 h1 h2
  have hx9r : (31276942552223433919/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (31276942552223433919/1024000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5673997/1048576) (5689331/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11097/2048) (7667/1048576) (by norm_num) hx9
  have hc9r : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6544106031/10000000000) := cos_encl2 _ (11097/2048) (isub (1608164629/2500000000) (6544106031/10000000000) (imul_nn (129765911/200000000) (6488468997/10000000000) pt178.1 hd9.1 (by norm_num)) (imul_nx (-27818517/5000000000) (27818517/5000000000) pt178.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512308783/2000000000) := sin_encl2 _ (11097/2048) (iadd (-7656632369/10000000000) (-1512308783/2000000000) (imul_py (-1521837969/2000000000) (-7608986439/10000000000) pt178.2 hd9.1 (by norm_num)) (imul_px (-11860631/2500000000) (11860631/2500000000) pt178.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6544106031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512308783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (125120633/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1035939087/5000000000) := imul_nn (125120633/625000000) (1035939087/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2424106427/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-73539203/312500000) := imul_px (-2424106427/10000000000) (-73539203/312500000) hp9 hs9 (by norm_num)
  have hS9 : (104837197/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (143379069/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-426371227/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-18030517/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp212 rp213 h1 h2
  have hx10r : (13110689260993469029/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (13110689260993469029/409600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (621195/1048576) (637301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1229/2048) (8053/1048576) (by norm_num) hx10
  have hc10r : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8296175091/10000000000) := cos_encl2 _ (1229/2048) (isub (820919093/1000000000) (8296175091/10000000000) (imul_nn (8252561319/10000000000) (4126402351/5000000000) pt179.1 hd10.1 (by norm_num)) (imul_px (-43370389/10000000000) (43370389/10000000000) pt179.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2855305869/5000000000) := sin_encl2 _ (1229/2048) (iadd (2791841559/5000000000) (2855305869/5000000000) (imul_nn (5647064157/10000000000) (5647230699/10000000000) pt179.2 hd10.1 (by norm_num)) (imul_px (-63381039/10000000000) (63381039/10000000000) pt179.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8296175091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2855305869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1207869741/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2485653767/10000000000) := imul_nn (1207869741/5000000000) (2485653767/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (102695289/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (855490839/5000000000) := imul_nn (102695289/625000000) (855490839/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (656353469/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (400318639/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (79038217/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (675185669/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp214 rp215 h1 h2
  have hx11r : (68266879468906547263/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (68266879468906547263/2048000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2010395/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3943/2048) (8421/1048576) (by norm_num) hx11
  have hc11r : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697878071/5000000000) := cos_encl2 _ (3943/2048) (isub (-3546498907/10000000000) (-1697878071/5000000000) (imul_py (-1735591747/5000000000) (-694214311/2000000000) pt180.1 hd11.1 (by norm_num)) (imul_px (-75315413/10000000000) (75315413/10000000000) pt180.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9406090023/10000000000) := sin_encl2 _ (3943/2048) (iadd (9350034201/10000000000) (9406090023/10000000000) (imul_nn (9377910899/10000000000) (375128533/400000000) pt180.2 hd11.1 (by norm_num)) (imul_nx (-13938349/5000000000) (13938349/5000000000) pt180.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1697878071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9406090023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-252717929/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-742141/7812500) := imul_px (-252717929/2500000000) (-742141/7812500) hp11 hc11 (by norm_num)
  have hi11 : (1307805333/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2681052669/10000000000) := imul_nn (1307805333/5000000000) (2681052669/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (20181777/125000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (281576079/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (851498209/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4031424007/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp216 rp217 h1 h2
  have hx12r : (141488099732225580157/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (141488099732225580157/4096000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1639477/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6421/2048) (4299/524288) (by norm_num) hx12
  have hc12r : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998943179/10000000000) := cos_encl2 _ (6421/2048) (isub (-5000159429/5000000000) (-9998943179/10000000000) (imul_py (-9999799103/10000000000) (-4999731467/5000000000) pt181.1 hd12.1 (by norm_num)) (imul_px (-103951/2000000000) (103951/2000000000) pt181.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817279/125000000) := sin_encl2 _ (6421/2048) (iadd (-9305177/5000000000) (1817279/125000000) (imul_nn (63384917/10000000000) (63387049/10000000000) pt181.2 hd12.1 (by norm_num)) (imul_nx (-81995271/10000000000) (81995271/10000000000) pt181.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9998943179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1817279/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1361758617/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1335392119/5000000000) := imul_px (-1361758617/5000000000) (-1335392119/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-5068401/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (39593863/10000000000) := imul_px (-5068401/10000000000) (39593863/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-554487537/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-209087803/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (680184887/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (407101787/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp218 rp219 h1 h2
  have hx13r : (146045651464449046461/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (146045651464449046461/4096000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1111341/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (2175/512) (2259/262144) (by norm_num) hx13
  have hc13r : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4401130763/10000000000) := cos_encl2 _ (2175/512) (isub (-4555396237/10000000000) (-4401130763/10000000000) (imul_py (-4478346641/10000000000) (-4478180359/10000000000) pt182.1 hd13.1 (by norm_num)) (imul_nx (-19262399/2500000000) (19262399/2500000000) pt182.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-556390011/625000000) := sin_encl2 _ (2175/512) (iadd (-8979755581/10000000000) (-556390011/625000000) (imul_py (-8941163871/10000000000) (-4470415943/5000000000) pt182.2 hd13.1 (by norm_num)) (imul_nx (-3859171/1000000000) (3859171/1000000000) pt182.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4401130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-556390011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-148715671/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-563315449/5000000000) := imul_px (-148715671/1250000000) (-563315449/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-469045609/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-455771/2000000) := imul_px (-469045609/2000000000) (-455771/2000000) hp13 hs13 (by norm_num)
  have hS13 : (-1149350221/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-193100813/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (105569639/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (179216287/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp220 rp221 h1 h2
  have hx14r : (1878316066136372081/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (1878316066136372081/51200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2762961/524288) (2772271/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10811/2048) (4655/524288) (by norm_num) hx14
  have hc14r : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (170033239/312500000) := cos_encl2 _ (10811/2048) (isub (1322752537/2500000000) (170033239/312500000) (imul_nn (2682965571/5000000000) (2683071327/5000000000) pt183.1 hd14.1 (by norm_num)) (imul_nx (-37460497/5000000000) (37460497/5000000000) pt183.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4195149823/5000000000) := sin_encl2 _ (10811/2048) (iadd (-2121480269/2500000000) (-4195149823/5000000000) (imul_py (-4219138331/5000000000) (-421897203/500000000) pt183.2 hd14.1 (by norm_num)) (imul_px (-23822207/5000000000) (23822207/5000000000) pt183.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (170033239/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4195149823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (325535087/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (10679421/78125000) := imul_nn (325535087/2500000000) (10679421/78125000) hp14 hc14 (by norm_num)
  have hi14 : (-1065964799/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2064888821/10000000000) := imul_px (-1065964799/5000000000) (-2064888821/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-498280047/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-22230077/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-134529151/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-272725951/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp222 rp223 h1 h2
  have hx15r : (154193670400505269469/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (154193670400505269469/4096000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3265641/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12775/2048) (4759/524288) (by norm_num) hx15
  have hc15r : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249227291/1250000000) := cos_encl2 _ (12775/2048) (isub (9985169023/10000000000) (1249227291/1250000000) (imul_nn (312165247/312500000) (9989699447/10000000000) pt184.1 hd15.1 (by norm_num)) (imul_nx (-4118881/10000000000) (4118881/10000000000) pt184.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363071601/10000000000) := sin_encl2 _ (12775/2048) (iadd (-272222371/5000000000) (-363071601/10000000000) (imul_py (-453767519/10000000000) (-56718603/1250000000) pt184.2 hd15.1 (by norm_num)) (imul_px (-90677223/10000000000) (90677223/10000000000) pt184.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1249227291/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363071601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2368954273/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2421706239/10000000000) := imul_nn (2368954273/10000000000) (2421706239/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-65965039/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-10767219/1250000000) := imul_px (-65965039/5000000000) (-10767219/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1372394179/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2243865623/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-604081643/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-358863703/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp224 rp225 h1 h2
  have hx16r : (78934214627778712319/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (78934214627778712319/2048000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (883773/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1745/2048) (9667/1048576) (by norm_num) hx16
  have hc16r : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6653796923/10000000000) := cos_encl2 _ (1745/2048) (isub (6514744209/10000000000) (6653796923/10000000000) (imul_nn (3292065329/5000000000) (3292205237/5000000000) pt185.1 hd16.1 (by norm_num)) (imul_px (-69386449/10000000000) (69386449/10000000000) pt185.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1896756463/2500000000) := sin_encl2 _ (1745/2048) (iadd (3732650207/5000000000) (1896756463/2500000000) (imul_nn (7526003211/10000000000) (1505264611/2000000000) pt185.2 hd16.1 (by norm_num)) (imul_px (-60702797/10000000000) (60702797/10000000000) pt185.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6653796923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1896756463/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (373377659/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (311758477/2000000000) := imul_nn (373377659/2500000000) (311758477/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (427856613/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (888710481/5000000000) := imul_nn (427856613/2500000000) (888710481/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (573180963/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (475332251/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (251631583/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1418557259/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp226 rp227 h1 h2
  have hx17r : (40330083649290840041/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (40330083649290840041/1024000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1767617/1048576) (1787711/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (217/128) (10047/1048576) (by norm_num) hx17
  have hc17r : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146815817/10000000000) := cos_encl2 _ (217/128) (isub (-41781891/312500000) (-1146815817/10000000000) (imul_py (-124194667/1000000000) (-1241889659/10000000000) pt186.1 hd17.1 (by norm_num)) (imul_px (-47536921/5000000000) (47536921/5000000000) pt186.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986895703/2000000000) := sin_encl2 _ (217/128) (iadd (9910223447/10000000000) (1986895703/2000000000) (imul_nn (9922123241/10000000000) (9922578721/10000000000) pt186.2 hd17.1 (by norm_num)) (imul_nx (-5949897/5000000000) (5949897/5000000000) pt186.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1146815817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1986895703/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-303441653/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-254575957/10000000000) := imul_px (-303441653/10000000000) (-254575957/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2199921369/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2254665919/10000000000) := imul_nn (2199921369/10000000000) (2254665919/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1281231581/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3548082051/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (540636907/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1836611589/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp228 rp229 h1 h2
  have hx18r : (20571859690349519917/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4116322939009097999/102400000000000000) := imul_nn (20571859690349519917/512000000000000000) (4116322939009097999/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (650151/262144) (655193/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (5099/2048) (2521/262144) (by norm_num) hx18
  have hc18r : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1972735133/2500000000) := cos_encl2 _ (5099/2048) (isub (-8007990441/10000000000) (-1972735133/2500000000) (imul_py (-7949649291/10000000000) (-3974640841/5000000000) pt187.1 hd18.1 (by norm_num)) (imul_px (-1166823/200000000) (1166823/200000000) pt187.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1228600899/2000000000) := sin_encl2 _ (5099/2048) (iadd (1497455691/2500000000) (1228600899/2000000000) (imul_nn (1516568341/2500000000) (1213310779/2000000000) pt187.2 hd18.1 (by norm_num)) (imul_nx (-382253/50000000) (382253/50000000) pt187.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1972735133/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1228600899/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-440968037/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-42481999/250000000) := imul_px (-440968037/2500000000) (-42481999/250000000) hp18 hc18 (by norm_num)
  have hi18 : (64494123/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1353082851/10000000000) := imul_nn (64494123/500000000) (1353082851/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (399295507/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1848802091/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (798613399/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5026306029/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp230 rp231 h1 h2
  have hx19r : (167653411034704347561/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10483306930452903911/256000000000000000) := imul_nn (167653411034704347561/4096000000000000000) (10483306930452903911/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (847221/262144) (852363/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6639/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9939655023/10000000000) := cos_encl2 _ (6639/2048) (isub (-4979868429/5000000000) (-9939655023/10000000000) (imul_py (-9949935209/10000000000) (-310920521/312500000) pt188.1 hd19.1 (by norm_num)) (imul_nx (-9801649/10000000000) (9801649/10000000000) pt188.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90176157/1000000000) := sin_encl2 _ (6639/2048) (iadd (-1096979341/10000000000) (-90176157/1000000000) (imul_py (-999394489/10000000000) (-499673211/5000000000) pt188.2 hd19.1 (by norm_num)) (imul_nx (-24396213/2500000000) (24396213/2500000000) pt188.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9939655023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-90176157/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2132556601/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2079855367/10000000000) := imul_px (-2132556601/10000000000) (-2079855367/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-117441383/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-7547681/400000000) := imul_px (-117441383/5000000000) (-7547681/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-1333965587/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-57763319/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3758184229/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1209403501/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp232 rp233 h1 h2
  have hx20r : (170573999923837057011/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85327442347663846421/2048000000000000000) := imul_nn (170573999923837057011/4096000000000000000) (85327442347663846421/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4136101/1048576) (4157275/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8099/2048) (10587/1048576) (by norm_num) hx20
  have hc20r : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3399779229/5000000000) := cos_encl2 _ (8099/2048) (isub (-1736645367/2500000000) (-3399779229/5000000000) (imul_py (-6873245129/10000000000) (-6872894797/10000000000) pt189.1 hd20.1 (by norm_num)) (imul_nx (-73336339/10000000000) (73336339/10000000000) pt189.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7193738473/10000000000) := sin_encl2 _ (8099/2048) (iadd (-293316033/400000000) (-7193738473/10000000000) (imul_py (-7263504761/10000000000) (-7263134537/10000000000) pt189.2 hd20.1 (by norm_num)) (imul_nx (-2168627/312500000) (2168627/312500000) pt189.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3399779229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7193738473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-36199579/250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-86534281/625000000) := imul_px (-36199579/250000000) (-86534281/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-305701933/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-146481273/1000000000) := imul_px (-305701933/2000000000) (-146481273/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2781948747/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-403900443/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (557418641/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1686400637/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp234 rp235 h1 h2
  have hx21r : (173352063081480345659/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (541982078710636291/12800000000000000) := imul_nn (173352063081480345659/4096000000000000000) (541982078710636291/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4847739/1048576) (4868997/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9489/2048) (10629/1048576) (by norm_num) hx21
  have hc21r : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-688967983/10000000000) := cos_encl2 _ (9489/2048) (isub (-111388369/1250000000) (-688967983/10000000000) (imul_py (-790057763/10000000000) (-197504293/2500000000) pt190.1 hd21.1 (by norm_num)) (imul_nx (-101049189/10000000000) (101049189/10000000000) pt190.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9960220931/10000000000) := sin_encl2 _ (9489/2048) (iadd (-4988375043/5000000000) (-9960220931/10000000000) (imul_py (-9968741583/10000000000) (-4984114717/5000000000) pt190.2 hd21.1 (by norm_num)) (imul_nx (-8008503/10000000000) (8008503/10000000000) pt190.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-688967983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9960220931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-45265879/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-68350189/5000000000) := imul_px (-45265879/2500000000) (-68350189/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-202717019/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1976239833/10000000000) := imul_px (-202717019/1000000000) (-1976239833/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2963012263/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-35046043/200000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (101252187/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1396561441/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp236 rp237 h1 h2
  have hx22r : (176000866251715461247/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88042162199030463879/2048000000000000000) := imul_nn (176000866251715461247/4096000000000000000) (88042162199030463879/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5525833/1048576) (5547703/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5407/1024) (10935/1048576) (by norm_num) hx22
  have hc22r : (5290289287/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1366603387/2500000000) := cos_encl2 _ (5407/1024) (isub (5290289287/10000000000) (1366603387/2500000000) (imul_nn (2689102593/5000000000) (5378497649/10000000000) pt191.1 hd22.1 (by norm_num)) (imul_nx (-87915899/10000000000) (87915899/10000000000) pt191.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-848649633/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4186929679/5000000000) := sin_encl2 _ (5407/1024) (iadd (-848649633/1000000000) (-4186929679/5000000000) (imul_py (-8430407051/10000000000) (-8429948637/10000000000) pt191.2 hd22.1 (by norm_num)) (imul_px (-56089279/10000000000) (56089279/10000000000) pt191.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5290289287/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1366603387/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-848649633/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4186929679/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (102404013/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (43359919/400000000) := imul_nn (102404013/1000000000) (43359919/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-1682884903/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-405231527/2500000000) := imul_px (-1682884903/10000000000) (-405231527/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-1938972133/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-26732167/400000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1480380529/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-224364667/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp238 rp239 h1 h2
  have hx23r : (89265952580368060717/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89308281752335528701/2048000000000000000) := imul_nn (89265952580368060717/2048000000000000000) (89308281752335528701/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6173431/1048576) (6195465/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12079/2048) (11017/1048576) (by norm_num) hx23
  have hc23r : (2306776081/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4653289507/5000000000) := cos_encl2 _ (12079/2048) (isub (2306776081/2500000000) (4653289507/5000000000) (imul_nn (9266585921/10000000000) (9267097417/10000000000) pt192.1 hd23.1 (by norm_num)) (imul_nx (-39481597/10000000000) (39481597/10000000000) pt192.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-3855145291/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28595359/78125000) := sin_encl2 _ (12079/2048) (iadd (-3855145291/10000000000) (-28595359/78125000) (imul_py (-3757779327/10000000000) (-939392979/2500000000) pt192.2 hd23.1 (by norm_num)) (imul_px (-24341491/2500000000) (24341491/2500000000) pt192.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2306776081/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4653289507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-3855145291/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-28595359/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (348880919/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1803063371/10000000000) := imul_nn (348880919/2000000000) (1803063371/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-373449323/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-172992519/2500000000) := imul_px (-373449323/5000000000) (-172992519/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-97283769/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (283689799/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-89091167/400000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-916334743/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (-1689949/31250000) (92723593/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-7744090911/2500000000) (-6369041007/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (8024261137/2000000000) (41470457533/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (8604158361/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (3603137389/1250000000) := iadd (8604158361/10000000000) (3603137389/1250000000) (iadd (-7879286831/2500000000) (-12645358421/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2705989837/10000000000) (3156381463/2000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (42953191/1000000000) (265359433/2500000000) hM hI23 (by norm_num)
  have f3 := icmul (-8589334429/5000000000) (-3978827937/2500000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (12147884179/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (32531044263/10000000000) := isub (12147884179/10000000000) (32531044263/10000000000) (isub (-3767427569/10000000000) (3070475081/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-214818097/2500000000) (-817689653/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-5193826693/5000000000) (-9619161171/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-5623462887/5000000000) (-1304606353/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12124591459/5000000000) (2507649121/1000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (324360973/10000000000) (177971943/5000000000) hM hi23 (by norm_num)
  have hYI := isub (2986654879/1250000000) (24752130237/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1936777060033/10000000000) (-483716458231/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1629037857/2500000000) (4346160889/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-174606588737/5000000000) (-168759442483/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-649228337/10000000000) (-450898179/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-349862405811/10000000000) (-67593956629/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1136680449/10000000000) (1567280701/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (26777385149/2000000000) (1157260931/80000000) hw hi23 (by norm_num)
  have hZI := isub (-71760467963/5000000000) (-33079911261/2500000000) g3 g4 (by norm_num)
  have hPR2 : (313874159/250000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (166120169/50000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-187046083/2500000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (1256562859/625000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (313874159/250000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 23 σ t (67/128) (17/32) (28483/2048) (1625215/8388608) (313874159/250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp106 rp107 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt240.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt240.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt240.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt240.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1708350951/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3394527741/5000000000) := imul_px (-1708350951/2500000000) (-3394527741/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-764104337/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-297283897/2000000000) := imul_px (-764104337/5000000000) (-297283897/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (791649049/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1605472259/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-764104337/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-297283897/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt241.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt241.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt241.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt241.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5178486099/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5116771947/10000000000) := imul_px (-5178486099/10000000000) (-5116771947/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2302231309/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (118044237/500000000) := imul_nn (2302231309/10000000000) (118044237/500000000) hp3 hs3 (by norm_num)
  have hS3 : (-2011889903/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1905827429/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (154804527/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (174893051/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp112 rp113 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt242.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt242.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt242.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt242.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2189801517/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4446792033/10000000000) := imul_nn (2189801517/5000000000) (4446792033/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (504807503/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2083083491/10000000000) := imul_nn (504807503/2500000000) (2083083491/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2367713131/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (635241151/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2793252647/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1478774373/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp115 rp116 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt243.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt243.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt243.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt243.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4029582003/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3960792241/10000000000) := imul_px (-4029582003/10000000000) (-3960792241/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-856105939/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1647076673/10000000000) := imul_px (-856105939/5000000000) (-1647076673/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-207733609/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1419827637/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1081040769/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1310472073/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp118 rp119 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt244.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt244.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt244.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt244.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (239108757/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3889494661/10000000000) := imul_nn (239108757/625000000) (3889494661/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-840998203/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-391806833/5000000000) := imul_px (-840998203/10000000000) (-391806833/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (54096781/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (154354189/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (120021283/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (526858407/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp121 rp122 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt245.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt245.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt245.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt245.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1335469829/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1270834391/10000000000) := imul_px (-1335469829/10000000000) (-1270834391/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (672616007/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (428998307/1250000000) := imul_nn (672616007/2000000000) (428998307/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (828401411/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1198832633/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3603122601/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3958844863/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp124 rp125 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt246.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt246.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt246.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt246.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-85407759/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1330360851/5000000000) := imul_px (-85407759/312500000) (-1330360851/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-209774061/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2026983877/10000000000) := imul_px (-209774061/1000000000) (-2026983877/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1904646877/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1461889069/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1505381991/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (965930493/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp127 rp128 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt247.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt247.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt247.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt247.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (41429707/200000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (267949887/1250000000) := imul_nn (41429707/200000000) (267949887/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2435814411/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2363046647/10000000000) := imul_px (-2435814411/10000000000) (-2363046647/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (166838473/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (681710027/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-46521621/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-431185661/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp130 rp131 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt248.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt248.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt248.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt248.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2433339281/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (500954481/2000000000) := imul_nn (2433339281/10000000000) (500954481/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1710279899/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (444961773/2500000000) := imul_nn (1710279899/10000000000) (444961773/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1300088877/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (12447197/39062500) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (779847479/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1348661431/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp133 rp134 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt249.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt249.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt249.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt249.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-10737763/100000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-126351291/1250000000) := imul_px (-10737763/100000000) (-126351291/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2648373567/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1357785819/5000000000) := imul_nn (2648373567/10000000000) (1357785819/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (763200727/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (271959013/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1714110523/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4064233069/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp136 rp137 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt250.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt250.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt250.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt250.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-555382241/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1361476231/5000000000) := imul_px (-555382241/2000000000) (-1361476231/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-25929239/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2518353/5000000000) := imul_px (-25929239/5000000000) (-2518353/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1250509751/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-273640179/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (422045321/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4059196363/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp139 rp140 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt251.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt251.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt251.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt251.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2345537/20000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-554754393/5000000000) := imul_px (-2345537/20000000) (-554754393/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1206116843/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1172563183/5000000000) := imul_px (-1206116843/5000000000) (-1172563183/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2423278251/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-207098643/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (482064441/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1714069997/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp142 rp143 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt252.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt252.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt252.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt252.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (682797833/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (715959197/5000000000) := imul_nn (682797833/5000000000) (715959197/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2152771591/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2084298557/10000000000) := imul_px (-2152771591/10000000000) (-2084298557/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-211536517/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-899483/40000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1188642709/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-4627857/125000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp145 rp146 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt253.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt253.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt253.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt253.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2421602589/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2474701913/10000000000) := imul_nn (2421602589/10000000000) (2474701913/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-17978029/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-8881013/2000000000) := imul_px (-17978029/2000000000) (-8881013/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (340980001/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2249831163/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-639266427/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-3317069/80000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp148 rp149 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt254.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt254.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt254.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt254.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (746370677/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (311945663/2000000000) := imul_nn (746370677/5000000000) (311945663/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (355464597/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (922583507/5000000000) := imul_nn (355464597/2000000000) (922583507/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1428330679/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1904779739/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (498790131/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1430533389/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp151 rp152 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161473328117846927223/4096000000000000000) := imul_nn (20174603919681606577/512000000000000000) (161473328117846927223/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28235/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (1755/1024) (155/16384) (by norm_num) hx17
  have hc17r : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333032741/2500000000) := cos_encl2 _ (1755/1024) (isub (-759735287/5000000000) (-333032741/2500000000) (imul_py (-1425832673/10000000000) (-285153773/2000000000) pt255.1 hd17.1 (by norm_num)) (imul_px (-93637901/10000000000) (93637901/10000000000) pt255.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911317123/10000000000) := sin_encl2 _ (1755/1024) (iadd (9883896157/10000000000) (9911317123/10000000000) (imul_nn (395895407/400000000) (1979565621/2000000000) pt255.2 hd17.1 (by norm_num)) (imul_nx (-6744509/5000000000) (6744509/5000000000) pt255.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-333032741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9911317123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-352567519/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-60466311/2000000000) := imul_px (-352567519/10000000000) (-60466311/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2243183123/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (229975397/1000000000) := imul_nn (2243183123/10000000000) (229975397/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2504093839/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3507227923/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1370986627/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3730287359/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp154 rp155 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8236547879891357029/204800000000000000) := imul_nn (10290807347516208149/256000000000000000) (8236547879891357029/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310281/524288) (1320375/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2569/1024) (5047/524288) (by norm_num) hx18
  have hc18r : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80064213/100000000) := cos_encl2 _ (2569/1024) (isub (-4060328677/5000000000) (-80064213/100000000) (imul_py (-8063726139/10000000000) (-1612670503/2000000000) pt256.1 hd18.1 (by norm_num)) (imul_px (-11386243/2000000000) (11386243/2000000000) pt256.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1198340549/2000000000) := sin_encl2 _ (2569/1024) (iadd (5836179601/10000000000) (1198340549/2000000000) (imul_nn (2956902081/5000000000) (739259773/1250000000) pt256.2 hd18.1 (by norm_num)) (imul_nx (-77624561/10000000000) (77624561/10000000000) pt256.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-80064213/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1198340549/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1829538717/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-352704827/2000000000) := imul_px (-1829538717/10000000000) (-352704827/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (642749313/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (674948571/5000000000) := imul_nn (642749313/5000000000) (674948571/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (337277561/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (435925947/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (100686797/250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5080184501/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp157 rp158 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20976551342460497581/512000000000000000) := imul_nn (83866455443570908017/2048000000000000000) (20976551342460497581/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (852309/262144) (857515/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6679/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916178513/10000000000) := cos_encl2 _ (6679/2048) (isub (-9940370593/10000000000) (-9916178513/10000000000) (imul_py (-9928519287/10000000000) (-9928029819/10000000000) pt257.1 hd19.1 (by norm_num)) (imul_nx (-5925653/5000000000) (5925653/5000000000) pt257.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1094880561/10000000000) := sin_encl2 _ (6679/2048) (iadd (-161514123/1250000000) (-1094880561/10000000000) (imul_py (-1193526193/10000000000) (-149183419/1250000000) pt257.2 hd19.1 (by norm_num)) (imul_nx (-98586791/10000000000) (98586791/10000000000) pt257.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9916178513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1094880561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-435587629/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2123227029/10000000000) := imul_px (-435587629/2000000000) (-2123227029/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-141551169/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-58608263/2500000000) := imul_px (-141551169/5000000000) (-58608263/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-1503383023/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-379523241/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1872184771/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4845751449/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp160 rp161 h1 h2
  have hx20r : (85327442347611494667/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170735769466713674791/4096000000000000000) := imul_nn (85327442347611494667/2048000000000000000) (170735769466713674791/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2078631/524288) (2089049/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (2035/512) (5209/524288) (by norm_num) hx20
  have hc20r : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6652615379/10000000000) := cos_encl2 _ (2035/512) (isub (-6799983813/10000000000) (-6652615379/10000000000) (imul_py (-840808199/1250000000) (-8407667/12500000) pt258.1 hd20.1 (by norm_num)) (imul_nx (-73518221/10000000000) (73518221/10000000000) pt258.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7332444021/10000000000) := sin_encl2 _ (2035/512) (iadd (-746646921/1000000000) (-7332444021/10000000000) (imul_py (-924954903/1250000000) (-7399274007/10000000000) pt258.2 hd20.1 (by norm_num)) (imul_nx (-33414993/5000000000) (33414993/5000000000) pt258.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6652615379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7332444021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1450990537/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1386705289/10000000000) := imul_px (-1450990537/10000000000) (-1386705289/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1593206171/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-76420613/500000000) := imul_px (-1593206171/10000000000) (-76420613/500000000) hp20 hs20 (by norm_num)
  have hS20 : (-73859339/250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-176622853/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2151163371/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3317339189/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp163 rp164 h1 h2
  have hx21r : (86717132593649426323/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1084477920582638561/25600000000000000) := imul_nn (86717132593649426323/2048000000000000000) (1084477920582638561/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4868783/1048576) (4889937/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4765/1024) (10577/1048576) (by norm_num) hx21
  have hc21r : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244809499/5000000000) := cos_encl2 _ (4765/1024) (isub (-138207491/2000000000) (-244809499/5000000000) (imul_py (-147585811/2500000000) (-590313209/10000000000) pt259.1 hd21.1 (by norm_num)) (imul_nx (-100694211/10000000000) (100694211/10000000000) pt259.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9976096881/10000000000) := sin_encl2 _ (4765/1024) (iadd (-312141073/312500000) (-9976096881/10000000000) (imul_py (-1996511907/2000000000) (-4991025841/5000000000) pt259.2 hd21.1 (by norm_num)) (imul_nx (-5954801/10000000000) (5954801/10000000000) pt259.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-244809499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9976096881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-35947819/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-4974263/500000000) := imul_px (-35947819/2500000000) (-4974263/500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1039206489/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2027034491/10000000000) := imul_px (-1039206489/5000000000) (-2027034491/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-774541209/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-186571379/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (72750393/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (645152349/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp166 rp167 h1 h2
  have hx22r : (88042162198978055159/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176167782544301626509/4096000000000000000) := imul_nn (88042162198978055159/2048000000000000000) (176167782544301626509/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5546943/1048576) (5568577/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10855/2048) (10817/1048576) (by norm_num) hx22
  have hc22r : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2816010243/5000000000) := cos_encl2 _ (10855/2048) (isub (5460047223/10000000000) (2816010243/5000000000) (imul_nn (5545886301/10000000000) (173318169/312500000) pt260.1 hd22.1 (by norm_num)) (imul_nx (-42919539/5000000000) (42919539/5000000000) pt260.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263393341/10000000000) := sin_encl2 _ (10855/2048) (iadd (-2094565937/2500000000) (-8263393341/10000000000) (imul_py (-4160524961/5000000000) (-8320607167/10000000000) pt260.2 hd22.1 (by norm_num)) (imul_px (-28606913/5000000000) (28606913/5000000000) pt260.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (2816010243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8263393341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (216546779/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (45765457/400000000) := imul_nn (216546779/2000000000) (45765457/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-1702031581/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1638640783/10000000000) := imul_px (-1702031581/10000000000) (-1638640783/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2015430941/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-144315473/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-407320297/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-69667217/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp169 rp170 h1 h2
  have hx23r : (44654140876141545749/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178701221848501168671/4096000000000000000) := imul_nn (44654140876141545749/1024000000000000000) (178701221848501168671/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6195451/1048576) (6217477/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6061/1024) (11013/1048576) (by norm_num) hx23
  have hc23r : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381362899/10000000000) := cos_encl2 _ (6061/1024) (isub (4653008617/5000000000) (9381362899/10000000000) (imul_nn (1868686477/2000000000) (2335986937/2500000000) pt261.1 hd23.1 (by norm_num)) (imul_nx (-37415151/10000000000) (37415151/10000000000) pt261.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-866014571/2500000000) := sin_encl2 _ (6061/1024) (iadd (-1830265141/5000000000) (-866014571/2500000000) (imul_py (-142495701/400000000) (-3562196041/10000000000) pt261.2 hd23.1 (by norm_num)) (imul_px (-98137757/10000000000) (98137757/10000000000) pt261.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9381362899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-866014571/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1802951757/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (931312369/5000000000) := imul_nn (1802951757/10000000000) (931312369/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-363390391/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-167782033/2500000000) := imul_px (-363390391/5000000000) (-167782033/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-13279949/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1141047373/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-235606197/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1019464217/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp194 rp195 h1 h2
  have hx24r : (90520507249773629483/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181126821953071609099/4096000000000000000) := imul_nn (90520507249773629483/2048000000000000000) (181126821953071609099/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (227489/1048576) (249695/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (233/1024) (11103/1048576) (by norm_num) hx24
  have hc24r : (1943562551/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2441532697/2500000000) := cos_encl2 _ (233/1024) (isub (1943562551/2000000000) (2441532697/2500000000) (imul_nn (9741698697/10000000000) (4871122423/5000000000) pt262.1 hd24.1 (by norm_num)) (imul_px (-11942971/5000000000) (11942971/5000000000) pt262.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (16816589/78125000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358964217/10000000000) := sin_encl2 _ (233/1024) (iadd (16816589/78125000) (2358964217/10000000000) (imul_nn (1127840287/5000000000) (451161407/2000000000) pt262.2 hd24.1 (by norm_num)) (imul_px (-51578591/5000000000) (51578591/5000000000) pt262.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1943562551/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (2441532697/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (16816589/78125000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2358964217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1841254767/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1896930497/10000000000) := imul_nn (1841254767/10000000000) (1896930497/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (407843211/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (91638977/2000000000) := imul_nn (407843211/10000000000) (91638977/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (1628775583/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (303797787/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1948218759/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-140317333/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp264 rp265 h1 h2
  have hx25r : (11460405014961756581/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (183453389886764559307/4096000000000000000) := imul_nn (11460405014961756581/256000000000000000) (183453389886764559307/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (822799/1048576) (845297/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1629/2048) (11249/1048576) (by norm_num) hx25
  have hc25r : (3461451529/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7076532371/10000000000) := cos_encl2 _ (1629/2048) (isub (3461451529/5000000000) (7076532371/10000000000) (imul_nn (6999516313/10000000000) (1749979779/2500000000) pt263.1 hd25.1 (by norm_num)) (imul_px (-15322651/2000000000) (15322651/2000000000) pt263.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1766500613/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (360830101/500000000) := sin_encl2 _ (1629/2048) (iadd (1766500613/2500000000) (360830101/500000000) (imul_nn (7141096761/10000000000) (7141507711/10000000000) pt263.2 hd25.1 (by norm_num)) (imul_px (-75094309/10000000000) (75094309/10000000000) pt263.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (3461451529/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (7076532371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1766500613/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (360830101/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (64198319/500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (84117837/625000000) := imul_nn (64198319/500000000) (84117837/625000000) hp25 hc25 (by norm_num)
  have hi25 : (32762663/250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1372525233/10000000000) := imul_nn (32762663/250000000) (1372525233/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (2912741963/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2191931631/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-637712239/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (811255901/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp267 rp268 h1 h2
  have hx26r : (92800363692438955371/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (185688695991509560333/4096000000000000000) := imul_nn (92800363692438955371/2048000000000000000) (185688695991509560333/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1394999/1048576) (1417929/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2747/2048) (11465/1048576) (by norm_num) hx26
  have hc26r : (1084089479/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1190629699/5000000000) := cos_encl2 _ (2747/2048) (isub (1084089479/5000000000) (1190629699/5000000000) (imul_nn (227465119/1000000000) (1137393583/5000000000) pt266.1 hd26.1 (by norm_num)) (imul_px (-13309029/1250000000) (13309029/1250000000) pt266.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4856188103/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9762702767/10000000000) := sin_encl2 _ (2747/2048) (iadd (4856188103/5000000000) (9762702767/10000000000) (imul_nn (9737248447/10000000000) (4868915263/5000000000) pt266.2 hd26.1 (by norm_num)) (imul_px (-24872241/10000000000) (24872241/10000000000) pt266.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (1084089479/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (1190629699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4856188103/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9762702767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (196976593/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (443824589/10000000000) := imul_nn (196976593/5000000000) (443824589/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1764716673/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (363918987/2000000000) := imul_nn (1764716673/10000000000) (363918987/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (3306695149/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4827687851/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (563502217/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (657712709/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-2338411303/10000000000) (-787923453/5000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (3134811259/2000000000) (18303232629/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (2560695709/2500000000) (5769719657/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (5894606957/2500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (23285028833/5000000000) := iadd (5894606957/2500000000) (23285028833/5000000000) (iadd (208369453/156250000) (2189413647/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (45988573207/10000000000) (537391433/80000000) hT hS26 (by norm_num)
  have f2 := imul_py (-637159187/5000000000) (-10741761/200000000) hM hI26 (by norm_num)
  have f3 := icmul (22941316749/5000000000) (4730946831/1000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-783807053/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (22565614001/10000000000) := isub (-783807053/10000000000) (22565614001/10000000000) (isub (46525661257/10000000000) (68448247499/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-209939/9765625) (-37548663/2000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (6135794067/2500000000) (791200059/312500000) hT hi26 (by norm_num)
  have hY := iadd (6082049683/2500000000) (25130658573/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1369747143/2500000000) (3087755713/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-881366297/10000000000) (-840997789/10000000000) hM hi26 (by norm_num)
  have hYI := isub (6319986361/10000000000) (7056877723/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-387722938657/2000000000) (-96835129857/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (543270111/1250000000) (3261165619/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-21510121737/2500000000) (-76297015847/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (383487129/5000000000) (1186800089/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-8527351269/1000000000) (-37555107879/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (21402299/1250000000) (289477099/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-176374673841/5000000000) (-341773136381/10000000000) hw hi26 (by norm_num)
  have hZI := isub (341944354773/10000000000) (353038824781/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5369893/5000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (34165220429/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-3216270419/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (5134288879/2500000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5369893/5000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (33/64) (67/128) (56993/4096) (48859/262144) (5369893/5000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp106 rp107 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6826501233/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-423911303/625000000) := imul_px (-6826501233/10000000000) (-423911303/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-778499941/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-758728663/5000000000) := imul_px (-778499941/5000000000) (-758728663/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3173498767/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (201088697/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-778499941/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-758728663/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1298791411/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2566983581/5000000000) := imul_px (-1298791411/2500000000) (-2566983581/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (283123551/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1161298339/5000000000) := imul_nn (283123551/1250000000) (1161298339/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2021666877/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-191654801/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (353994263/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (100642419/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp112 rp113 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1090147567/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2213685393/5000000000) := imul_nn (1090147567/2500000000) (2213685393/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2060561909/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2123452157/10000000000) := imul_nn (2060561909/10000000000) (2123452157/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2338923391/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (313852847/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (553710087/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2928591509/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp115 rp116 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4012198179/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-985829113/2500000000) := imul_px (-4012198179/10000000000) (-985829113/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1753088953/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1687950099/10000000000) := imul_px (-1753088953/10000000000) (-1687950099/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-418318697/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-358123419/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (507730741/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (124064141/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp118 rp119 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (479400837/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3898528933/10000000000) := imul_nn (479400837/1250000000) (3898528933/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-397710033/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-738670293/10000000000) := imul_px (-397710033/5000000000) (-738670293/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (540482977/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2466035257/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (27505177/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (501971117/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp121 rp122 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1378263111/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-52563413/400000000) := imul_px (-1378263111/10000000000) (-52563413/400000000) hp7 hc7 (by norm_num)
  have hi7 : (1673145057/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3415150677/10000000000) := imul_nn (1673145057/5000000000) (3415150677/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (783668797/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (287987483/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (356633153/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1958560897/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp124 rp125 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2704551817/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1316165411/5000000000) := imul_px (-2704551817/10000000000) (-1316165411/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-533605563/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-515912513/2500000000) := imul_px (-533605563/2500000000) (-515912513/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-96044151/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-148038089/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (715954639/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (926735871/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp127 rp128 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2105504793/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1088548171/5000000000) := imul_nn (2105504793/10000000000) (1088548171/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2405433349/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-233326841/1000000000) := imul_px (-2405433349/10000000000) (-233326841/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (184621773/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (174178863/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-973524071/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-119949167/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp130 rp131 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2406526709/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (495640633/2000000000) := imul_nn (2406526709/10000000000) (495640633/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1747217377/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (908623839/5000000000) := imul_nn (1747217377/10000000000) (908623839/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1295574241/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3174918617/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (386846653/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (133745101/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp133 rp134 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1115320821/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-65800447/625000000) := imul_px (-1115320821/10000000000) (-65800447/625000000) hp11 hc11 (by norm_num)
  have hi11 : (657945879/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2698949439/10000000000) := imul_nn (657945879/2500000000) (2698949439/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1475827661/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (424422293/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1702738411/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4036400449/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp136 rp137 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1388227797/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1360897719/5000000000) := imul_px (-1388227797/5000000000) (-1360897719/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-9611867/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-49377087/10000000000) := imul_px (-9611867/1000000000) (-49377087/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1300627933/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-599683973/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (413669769/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1993511681/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp139 rp140 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-5660749/50000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1068509307/10000000000) := imul_px (-5660749/50000000) (-1068509307/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-303928593/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1182112477/5000000000) := imul_px (-303928593/1250000000) (-1182112477/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2432777733/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-325819/1953125) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (13717647/156250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (202849801/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp142 rp143 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (70130987/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (7344633/50000000) := imul_nn (70130987/500000000) (7344633/50000000) hp14 hc14 (by norm_num)
  have hi14 : (-2127817027/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-411887731/2000000000) := imul_px (-2127817027/10000000000) (-411887731/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1030157993/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4981667/250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1249887619/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-436640247/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp145 rp146 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (302846149/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2475120117/10000000000) := imul_nn (302846149/1250000000) (2475120117/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-46734429/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-29681/200000000) := imul_px (-46734429/10000000000) (-29681/200000000) hp15 hs15 (by norm_num)
  have hS15 : (1392611199/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2275853437/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-40519439/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-438124297/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp148 rp149 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1460243189/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1526292499/10000000000) := imul_nn (1460243189/10000000000) (1526292499/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (902450697/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (936062633/5000000000) := imul_nn (902450697/5000000000) (936062633/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (713213597/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (237634121/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (254139673/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1434000969/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp151 rp152 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-12337691/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-21516279/625000000) := imul_px (-12337691/312500000) (-21516279/625000000) hp17 hc17 (by norm_num)
  have hi17 : (1118220901/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1146790813/5000000000) := imul_nn (1118220901/5000000000) (1146790813/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (614512069/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (108058921/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (686180287/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (745516519/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp154 rp155 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-37085157/200000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-55885047/312500000) := imul_px (-37085157/200000000) (-55885047/312500000) hp18 hc18 (by norm_num)
  have hi18 : (156398749/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1315320683/10000000000) := imul_nn (156398749/1250000000) (1315320683/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (301895213/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (26086937/156250000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (199795557/500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2521451639/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp157 rp158 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2172953723/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2117596487/10000000000) := imul_px (-2172953723/10000000000) (-2117596487/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-162135441/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-17191697/625000000) := imul_px (-162135441/5000000000) (-17191697/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-1569163297/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-448032519/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1835820129/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2383918063/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp160 rp161 h1 h2
  have hx20r : (170735769466608921657/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (8540832711904982837/204800000000000000) := imul_nn (170735769466608921657/4096000000000000000) (8540832711904982837/204800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (130551/32768) (131209/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (2045/512) (329/32768) (by norm_num) hx20
  have hc20r : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6504736681/10000000000) := cos_encl2 _ (2045/512) (isub (-3328133461/5000000000) (-6504736681/10000000000) (imul_py (-6580667647/10000000000) (-1645083989/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-3023971/400000000) (3023971/400000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373157227/500000000) := sin_encl2 _ (2045/512) (iadd (-1519133519/2000000000) (-373157227/500000000) (imul_py (-1882398957/2500000000) (-7529216307/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-66071767/10000000000) (66071767/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6504736681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-373157227/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-88770251/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-677940347/5000000000) := imul_px (-88770251/625000000) (-677940347/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-202596839/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1555656147/10000000000) := imul_px (-202596839/1250000000) (-1555656147/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2989487313/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1803913213/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1025432773/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3212179979/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp163 rp164 h1 h2
  have hx21r : (173516467293117359633/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (54249584187200227/1280000000000000) := imul_nn (173516467293117359633/4096000000000000000) (54249584187200227/1280000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1222455/262144) (1227721/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9571/2048) (2633/262144) (by norm_num) hx21
  have hc21r : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29000803/1000000000) := cos_encl2 _ (9571/2048) (isub (-245378273/5000000000) (-29000803/1000000000) (imul_py (-78078427/2000000000) (-390372441/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-100364411/10000000000) (100364411/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987951621/10000000000) := sin_encl2 _ (9571/2048) (iadd (-9996297931/10000000000) (-9987951621/10000000000) (imul_py (-4996188397/5000000000) (-4995936379/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-3921137/10000000000) (3921137/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-29000803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9987951621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-51058383/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-736581/125000000) := imul_px (-51058383/5000000000) (-736581/125000000) hp21 hc21 (by norm_num)
  have hi21 : (-208003259/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1014721623/5000000000) := imul_px (-208003259/1000000000) (-1014721623/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3091604079/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1862839693/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-7291761/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1182736733/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp166 rp167 h1 h2
  have hx22r : (176167782544196759389/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (8812562034527116263/204800000000000000) := imul_nn (176167782544196759389/4096000000000000000) (8812562034527116263/204800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1392141/262144) (1397491/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (10897/2048) (2675/262144) (by norm_num) hx22
  have hc22r : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5799381943/10000000000) := cos_encl2 _ (10897/2048) (isub (2815809977/5000000000) (5799381943/10000000000) (imul_nn (2857676079/5000000000) (5715649739/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-20933051/2500000000) (20933051/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4073408303/5000000000) := sin_encl2 _ (10897/2048) (iadd (-4131946203/5000000000) (-4073408303/5000000000) (imul_py (-4102784057/5000000000) (-4102570449/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-14581073/2500000000) (14581073/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5799381943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4073408303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (279189243/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (294533913/2500000000) := imul_nn (279189243/2500000000) (294533913/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1678797217/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1615523477/10000000000) := imul_px (-1678797217/10000000000) (-1615523477/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1974847107/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-684704041/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1707964261/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-54098343/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp169 rp170 h1 h2
  have hx23r : (89350610924198122279/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (8939294009616563997/204800000000000000) := imul_nn (89350610924198122279/2048000000000000000) (8939294009616563997/204800000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1554281/262144) (1559703/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (3041/512) (2711/262144) (by norm_num) hx23
  have hc23r : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4724943181/5000000000) := cos_encl2 _ (3041/512) (isub (9379679529/10000000000) (4724943181/5000000000) (imul_nn (9414531211/10000000000) (235375867/250000000) pt269.1 hd23.1 (by norm_num)) (imul_nx (-17425841/5000000000) (17425841/5000000000) pt269.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3272485783/10000000000) := sin_encl2 _ (3041/512) (iadd (-866849969/2500000000) (-3272485783/10000000000) (imul_py (-421254117/1250000000) (-3369852723/10000000000) pt269.2 hd23.1 (by norm_num)) (imul_px (-4868347/500000000) (4868347/500000000) pt269.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4724943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3272485783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1817223121/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (117264359/625000000) := imul_nn (1817223121/10000000000) (117264359/625000000) hp23 hc23 (by norm_num)
  have hi23 : (-688435663/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-317006397/5000000000) := imul_px (-688435663/10000000000) (-317006397/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-78811993/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1191525703/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-599099981/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-533399769/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp194 rp195 h1 h2
  have hx24r : (181126821952966627993/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (9060631470324551393/204800000000000000) := imul_nn (181126821952966627993/4096000000000000000) (9060631470324551393/204800000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (124777/524288) (135831/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (509/2048) (5527/524288) (by norm_num) hx24
  have hc24r : (4833133923/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (971866937/1000000000) := cos_encl2 _ (509/2048) (isub (4833133923/5000000000) (971866937/1000000000) (imul_nn (4846099657/5000000000) (4846368951/5000000000) pt270.1 hd24.1 (by norm_num)) (imul_px (-6482867/2500000000) (6482867/2500000000) pt270.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1178763589/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2562023919/10000000000) := sin_encl2 _ (509/2048) (iadd (1178763589/5000000000) (2562023919/10000000000) (imul_nn (1229853603/5000000000) (2459843891/10000000000) pt270.2 hd24.1 (by norm_num)) (imul_px (-25545007/2500000000) (25545007/2500000000) pt270.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4833133923/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (971866937/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1178763589/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2562023919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1831488443/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1887711799/10000000000) := imul_nn (1831488443/10000000000) (1887711799/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (111671429/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (62204539/1250000000) := imul_nn (111671429/2500000000) (62204539/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (1673864457/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1539618751/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-60928569/312500000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-284581613/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp264 rp265 h1 h2
  have hx25r : (22931673735832440151/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (9177014976701801249/204800000000000000) := imul_nn (22931673735832440151/512000000000000000) (9177014976701801249/204800000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (845281/1048576) (867871/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1673/2048) (11295/1048576) (by norm_num) hx25
  have hc25r : (1691489729/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3461706633/5000000000) := cos_encl2 _ (1673/2048) (isub (1691489729/2500000000) (3461706633/5000000000) (imul_nn (427780471/625000000) (3422442323/5000000000) pt271.1 hd25.1 (by norm_num)) (imul_px (-3926431/500000000) (3926431/500000000) pt271.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (7216082567/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3681984153/5000000000) := sin_encl2 _ (1673/2048) (iadd (7216082567/10000000000) (3681984153/5000000000) (imul_nn (7289813963/10000000000) (729023691/1000000000) pt271.2 hd25.1 (by norm_num)) (imul_px (-18432849/2500000000) (18432849/2500000000) pt271.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1691489729/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (3461706633/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (7216082567/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (3681984153/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (250971701/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (329190919/2500000000) := imul_nn (250971701/2000000000) (329190919/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (334585337/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1400552821/10000000000) := imul_nn (334585337/2500000000) (1400552821/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1464361481/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2198000589/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-30568643/500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (166277919/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp267 rp268 h1 h2
  have hx26r : (185688695991404465241/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (9288833229901808231/204800000000000000) := imul_nn (185688695991404465241/4096000000000000000) (9288833229901808231/204800000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1417519/1048576) (1440465/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2791/2048) (11473/1048576) (by norm_num) hx26
  have hc26r : (978943417/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (434424743/2000000000) := cos_encl2 _ (2791/2048) (isub (978943417/5000000000) (434424743/2000000000) (imul_nn (516235867/2500000000) (2065067081/10000000000) pt272.1 hd26.1 (by norm_num)) (imul_px (-53528317/5000000000) (53528317/5000000000) pt272.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9761271223/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9807046791/10000000000) := sin_encl2 _ (2791/2048) (iadd (9761271223/10000000000) (9807046791/10000000000) (imul_nn (4891933083/5000000000) (1223056481/1250000000) pt272.2 hd26.1 (by norm_num)) (imul_px (-22594943/10000000000) (22594943/10000000000) pt272.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (978943417/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (434424743/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9761271223/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9807046791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (71148717/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (404845401/10000000000) := imul_nn (71148717/2000000000) (404845401/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (886800393/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (456964969/2500000000) := imul_nn (886800393/5000000000) (456964969/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (3284466547/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4800846579/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (581113963/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2659249471/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp274 rp275 h1 h2
  have hx27r : (23479953813016358039/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (9396430904980907879/204800000000000000) := imul_nn (23479953813016358039/512000000000000000) (9396430904980907879/204800000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1967829/1048576) (1990955/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1933/1024) (11563/1048576) (by norm_num) hx27
  have hc27r : (-3220997049/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1505621343/5000000000) := cos_encl2 _ (1933/1024) (isub (-3220997049/10000000000) (-1505621343/5000000000) (imul_py (-3116214603/10000000000) (-779006283/2500000000) pt273.1 hd27.1 (by norm_num)) (imul_px (-52391223/5000000000) (52391223/5000000000) pt273.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (2366780499/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (381457073/400000000) := sin_encl2 _ (1933/1024) (iadd (2366780499/2500000000) (381457073/400000000) (imul_nn (4750742771/5000000000) (9502063279/10000000000) pt273.2 hd27.1 (by norm_num)) (imul_nx (-17181773/5000000000) (17181773/5000000000) pt273.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-3220997049/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1505621343/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (2366780499/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (381457073/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-117753467/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-268216747/5000000000) := imul_px (-117753467/2000000000) (-268216747/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (1686506823/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1743167261/10000000000) := imul_nn (1686506823/10000000000) (1743167261/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (673924803/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (852882617/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2848734749/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1100604183/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp277 rp278 h1 h2
  have hx28r : (94956165824180743097/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1187514382314009063/25600000000000000) := imul_nn (94956165824180743097/2048000000000000000) (1187514382314009063/25600000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1249385/524288) (1260951/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (4903/2048) (5783/524288) (by norm_num) hx28
  have hc28r : (-3704278561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3629067383/5000000000) := cos_encl2 _ (4903/2048) (isub (-3704278561/5000000000) (-3629067383/5000000000) (imul_py (-1466713801/2000000000) (-7333122883/10000000000) pt276.1 hd28.1 (by norm_num)) (imul_px (-74988117/10000000000) (74988117/10000000000) pt276.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (419820887/625000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (214979037/312500000) := sin_encl2 _ (4903/2048) (iadd (419820887/625000000) (214979037/312500000) (imul_nn (849753113/1250000000) (849804809/1250000000) pt276.2 hd28.1 (by norm_num)) (imul_nx (-10111339/1250000000) (10111339/1250000000) pt276.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-3704278561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3629067383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (419820887/625000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (214979037/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-332263901/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1268609321/10000000000) := imul_px (-332263901/2500000000) (-1268609321/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (1174050817/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (1234114937/10000000000) := imul_nn (1174050817/10000000000) (1234114937/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (170830451/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (748950941/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2011392783/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5636531669/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp280 rp281 h1 h2
  have hx29r : (23989036404795649663/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (76801283290352049/1638400000000000) := imul_nn (23989036404795649663/512000000000000000) (76801283290352049/1638400000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1505311/524288) (1517025/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (5903/2048) (5857/524288) (by norm_num) hx29
  have hc29r : (-4847209133/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636534407/10000000000) := cos_encl2 _ (5903/2048) (isub (-4847209133/5000000000) (-9636534407/10000000000) (imul_py (-9665777907/10000000000) (-4832587383/5000000000) pt279.1 hd29.1 (by norm_num)) (imul_px (-28640359/10000000000) (28640359/10000000000) pt279.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1227797691/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2671714761/10000000000) := sin_encl2 _ (5903/2048) (iadd (1227797691/5000000000) (2671714761/10000000000) (imul_nn (2563575083/10000000000) (128186753/500000000) pt279.2 hd29.1 (by norm_num)) (imul_nx (-107979701/10000000000) (107979701/10000000000) pt279.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-4847209133/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9636534407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1227797691/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (2671714761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-853970929/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1653661317/10000000000) := imul_px (-853970929/5000000000) (-1653661317/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (16855533/400000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (117674247/2500000000) := imul_nn (16855533/400000000) (117674247/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-1365193/40000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (1342142447/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4444173891/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (6107228657/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2828387/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp283 rp284 h1 h2
  have hx30r : (193844442373017284537/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (9696813735121375507/204800000000000000) := imul_nn (193844442373017284537/4096000000000000000) (9696813735121375507/204800000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3504941/1048576) (3528915/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (6869/2048) (11987/1048576) (by norm_num) hx30
  have hc30r : (-4899677123/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-609407217/625000000) := cos_encl2 _ (6869/2048) (isub (-4899677123/5000000000) (-609407217/625000000) (imul_py (-4887627113/5000000000) (-2443653873/2500000000) pt282.1 hd30.1 (by norm_num)) (imul_nx (-1205001/500000000) (1205001/500000000) pt282.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-554980857/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998145121/5000000000) := sin_encl2 _ (6869/2048) (iadd (-554980857/2500000000) (-998145121/5000000000) (imul_py (-65880491/312500000) (-1054018979/5000000000) pt282.2 hd30.1 (by norm_num)) (imul_nx (-27936929/2500000000) (27936929/2500000000) pt282.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-4899677123/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-609407217/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-554980857/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-998145121/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1696512901/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-821895337/5000000000) := imul_px (-1696512901/10000000000) (-821895337/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-15372967/400000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-67308919/2000000000) := imul_px (-15372967/400000000) (-67308919/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2037811151/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-301648227/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1014962429/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (2885342031/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2780257/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (713965/4194304) := rpow_mid 31 (by norm_num) rp286 rp287 h1 h2
  have hx31r : (195713232745167953607/4096000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (305946797499678839/6400000000000000) := imul_nn (195713232745167953607/4096000000000000000) (305946797499678839/6400000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (31123/8192) (31309/8192) hx31r (by norm_num)
  have hd31 := dtrig _ (1951/512) (93/8192) (by norm_num) hx31
  have hc31r : (-1978777773/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7773796413/10000000000) := cos_encl2 _ (1951/512) (isub (-1978777773/2500000000) (-7773796413/10000000000) (imul_py (-784470651/1000000000) (-1568840199/2000000000) pt285.1 hd31.1 (by norm_num)) (imul_nx (-35202291/5000000000) (35202291/5000000000) pt285.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-251628671/400000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3056101231/5000000000) := sin_encl2 _ (1951/512) (iadd (-251628671/400000000) (-3056101231/5000000000) (imul_py (-6201659437/10000000000) (-31006299/50000000) pt285.2 hd31.1 (by norm_num)) (imul_nx (-44528669/5000000000) (44528669/5000000000) pt285.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-1978777773/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7773796413/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-251628671/400000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3056101231/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1347330163/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1288244241/10000000000) := imul_px (-1347330163/10000000000) (-1288244241/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-267705417/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-506445577/5000000000) := imul_px (-267705417/2500000000) (-506445577/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1692570657/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-397473117/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (186814253/625000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1189448227/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2734435/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2809489/16777216) := rpow_mid 32 (by norm_num) rp289 rp290 h1 h2
  have hx32r : (197522686308210811547/4096000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (9880813058884593279/204800000000000000) := imul_nn (197522686308210811547/4096000000000000000) (9880813058884593279/204800000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4447021/1048576) (4470995/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (8709/2048) (11987/1048576) (by norm_num) hx32
  have hc32r : (-2270723971/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-867256921/2000000000) := cos_encl2 _ (8709/2048) (isub (-2270723971/5000000000) (-867256921/2000000000) (imul_py (-4439011301/10000000000) (-2219360623/5000000000) pt288.1 hd32.1 (by norm_num)) (imul_nx (-102436641/10000000000) (102436641/10000000000) pt288.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4505751563/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4454713387/5000000000) := sin_encl2 _ (8709/2048) (iadd (-4505751563/5000000000) (-4454713387/5000000000) (imul_py (-8960757707/10000000000) (-8960172193/10000000000) pt288.2 hd32.1 (by norm_num)) (imul_nx (-50745419/10000000000) (50745419/10000000000) pt288.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-2270723971/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-867256921/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4505751563/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-4454713387/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-760504487/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-353374731/5000000000) := imul_px (-760504487/10000000000) (-353374731/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-754526821/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1452103161/10000000000) := imul_px (-754526821/5000000000) (-1452103161/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-4145645801/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-229664193/1000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (739987203/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (3305689747/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (336343/2097152) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (172829/1048576) := rpow_mid 33 (by norm_num) rp292 rp293 h1 h2
  have hx33r : (49819113862651266319/1024000000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (9968543057743508933/204800000000000000) := imul_nn (49819113862651266319/1024000000000000000) (9968543057743508933/204800000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (4895895/1048576) (4920169/1048576) hx33r (by norm_num)
  have hd33 := dtrig _ (4793/1024) (12137/1048576) (by norm_num) hx33
  have hc33r : (-216442587/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-100742753/5000000000) := cos_encl2 _ (4793/1024) (isub (-216442587/5000000000) (-100742753/5000000000) (imul_py (-63439193/2000000000) (-63434943/2000000000) pt291.1 hd33.1 (by norm_num)) (imul_nx (-115689209/10000000000) (115689209/10000000000) pt291.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-9998639533/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9990627069/10000000000) := sin_encl2 _ (4793/1024) (iadd (-9998639533/10000000000) (-9990627069/10000000000) (imul_py (-999496807/1000000000) (-2498574633/2500000000) pt291.2 hd33.1 (by norm_num)) (imul_nx (-3671463/10000000000) (3671463/10000000000) pt291.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (-216442587/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-100742753/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-9998639533/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-9990627069/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (-71349251/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-16157207/5000000000) := imul_px (-71349251/10000000000) (-16157207/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1648001549/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-400576291/2500000000) := imul_px (-1648001549/10000000000) (-400576291/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-1054248763/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-291119543/1250000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-168027143/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1703384583/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (1109893257/10000000000) (2042606979/10000000000) hM hS33 (by norm_num)
  have e2 := imul_px (-2339088793/10000000000) (1185632189/500000000) hT hI33 (by norm_num)
  have e3 := icmul (-2354525283/10000000000) (-533187831/5000000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (-3583720819/10000000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (24688875097/10000000000) := iadd (-3583720819/10000000000) (24688875097/10000000000) (iadd (-76824721/625000000) (25755250759/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-58704359831/10000000000) (-32405812723/10000000000) hT hS33 (by norm_num)
  have f2 := imul_nx (-206269227/2500000000) (20347037/2500000000) hM hI33 (by norm_num)
  have f3 := icmul (-54384051117/10000000000) (-13219017603/2500000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (-5909677567/10000000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (11401657651/5000000000) := isub (-5909677567/10000000000) (11401657651/5000000000) (isub (-58785747979/10000000000) (-6316147163/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (15399837/10000000000) (17279897/5000000000) hM hr33 (by norm_num)
  have u2 := imul_px (-22941662189/10000000000) (-22294965383/10000000000) hT hi33 (by norm_num)
  have hY := iadd (-1432891397/625000000) (-22260405589/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-993245677/10000000000) (-89926533/2000000000) hT hr33 (by norm_num)
  have v2 := imul_nx (381799277/5000000000) (798250751/10000000000) hM hi33 (by norm_num)
  have hYI := isub (-447874107/2500000000) (-1213231219/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940449533463/10000000000) (-1938536568283/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (173928833/400000000) (6525421143/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (3132133661/5000000000) (6922481041/5000000000) hw hr33 (by norm_num)
  have g2 := imul_px (-67211901/625000000) (-174179417/2500000000) hwi hi33 (by norm_num)
  have hZ := iadd (2594438453/5000000000) (6574122207/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5819799/1250000000) (-702551/500000000) hwi hr33 (by norm_num)
  have g4 := imul_nx (77653178849/2500000000) (319786383691/10000000000) hw hi33 (by norm_num)
  have hZI := isub (-319832942083/10000000000) (-19414172901/625000000) g3 g4 (by norm_num)
  have hPR2 : (7559585199/10000000000) ≤ PRe2 33 σ t ∧ PRe2 33 σ t ≤ (36185208911/10000000000) := PRe2_encl 33 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-6110720903/10000000000) ≤ PIm2 33 σ t ∧ PIm2 33 σ t ≤ (2291465249/1000000000) := PIm2_encl 33 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7559585199/10000000000)^2 ≤ PRe2 33 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 33 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 33 σ t (33/64) (67/128) (14255/1024) (172829/1048576) (7559585199/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp196 rp197 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt240.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt240.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt240.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt240.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6796499157/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-844048843/1250000000) := imul_px (-6796499157/10000000000) (-844048843/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1519955393/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1478391979/10000000000) := imul_px (-1519955393/10000000000) (-1478391979/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3203500843/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (405951157/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1519955393/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1478391979/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp198 rp199 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt241.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt241.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt241.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt241.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5134229969/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2536521493/5000000000) := imul_px (-5134229969/10000000000) (-2536521493/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1141277989/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (117035413/500000000) := imul_nn (1141277989/5000000000) (117035413/500000000) hp3 hs3 (by norm_num)
  have hS3 : (-965364563/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-182543373/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (152520117/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (862316281/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp200 rp201 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt242.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt242.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt242.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt242.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4332426091/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2199445551/5000000000) := imul_nn (4332426091/10000000000) (2199445551/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1997478931/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (82425779/400000000) := imul_nn (1997478931/10000000000) (82425779/400000000) hp4 hs4 (by norm_num)
  have hS4 : (480339393/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (643364343/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (690019879/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (730740189/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp202 rp203 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt243.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt243.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt243.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt243.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1989616141/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-48891273/125000000) := imul_px (-1989616141/5000000000) (-48891273/125000000) hp5 hc5 (by norm_num)
  have hi5 : (-1690817751/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-406624081/2500000000) := imul_px (-1690817751/10000000000) (-406624081/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1577535317/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-334461117/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (213852353/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (81029027/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp204 rp205 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt244.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt244.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt244.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt244.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3772560303/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3835428043/10000000000) := imul_nn (3772560303/10000000000) (3835428043/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-207326939/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-386360511/5000000000) := imul_px (-207326939/2500000000) (-386360511/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1097512493/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (99903343/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (239954009/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (52374341/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp206 rp207 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt245.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt245.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt245.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt245.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-82207553/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1251660743/10000000000) := imul_px (-82207553/625000000) (-1251660743/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3312339741/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (676041231/2000000000) := imul_nn (3312339741/10000000000) (676041231/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (439852069/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (77870177/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (568367/1600000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (780789913/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp208 rp209 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt246.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt246.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt246.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt246.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-537801383/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2617845767/10000000000) := imul_px (-537801383/2000000000) (-2617845767/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-82557473/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-997160123/5000000000) := imul_px (-82557473/400000000) (-997160123/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1809302777/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-274384587/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (59534277/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1909629319/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp210 rp211 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt247.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt247.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt247.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt247.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2036229879/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2107116413/10000000000) := imul_nn (2036229879/10000000000) (2107116413/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-239435841/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-580707243/2500000000) := imul_px (-239435841/1000000000) (-580707243/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (113463551/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (367596739/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-181200297/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-413199653/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp212 rp213 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt248.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt248.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt248.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt248.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (47799143/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (492023427/2000000000) := imul_nn (47799143/200000000) (492023427/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (419947159/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (437028961/2500000000) := imul_nn (419947159/2500000000) (437028961/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (654221063/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3195310613/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (773787151/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1334916191/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp214 rp215 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt249.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt249.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt249.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt249.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1053847813/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-992050569/10000000000) := imul_px (-1053847813/10000000000) (-992050569/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (129961103/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (533034531/2000000000) := imul_nn (129961103/500000000) (533034531/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1563036439/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (550815011/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3373009211/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2000044423/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp216 rp217 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt250.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt250.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt250.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt250.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1361761061/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2670600701/10000000000) := imul_px (-1361761061/5000000000) (-2670600701/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-12715361/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-493987/1000000000) := imul_px (-12715361/2500000000) (-493987/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1160485683/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-467340657/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3322147767/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (249696811/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp218 rp219 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt251.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt251.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt251.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt251.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-574750919/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-108749699/1000000000) := imul_px (-574750919/5000000000) (-108749699/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2364377161/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-18388807/80000000) := imul_px (-2364377161/10000000000) (-18388807/80000000) hp13 hs13 (by norm_num)
  have hS13 : (-2309987521/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1554837647/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (478885303/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1696548101/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp220 rp221 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt252.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt252.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt252.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt252.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (133772849/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (350674441/2500000000) := imul_nn (133772849/1000000000) (350674441/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-84353631/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-510441273/2500000000) := imul_px (-84353631/400000000) (-510441273/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-972259031/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-152139883/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1151070169/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-345216991/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp222 rp223 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt253.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt253.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt253.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt253.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1185453867/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (242289539/1000000000) := imul_nn (1185453867/5000000000) (242289539/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-11001043/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-43475471/10000000000) := imul_px (-11001043/1250000000) (-43475471/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1398648703/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2270755507/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1239078513/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-194346231/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp224 rp225 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt254.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt254.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt254.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt254.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (730377421/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (61052261/400000000) := imul_nn (730377421/5000000000) (61052261/400000000) hp16 hc16 (by norm_num)
  have hi16 : (108702403/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (225703607/1250000000) := imul_nn (108702403/625000000) (225703607/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (571880709/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (237316377/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (100031987/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (708468197/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp226 rp227 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161473328117846927223/4096000000000000000) := imul_nn (20174603919681606577/512000000000000000) (161473328117846927223/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28235/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (1755/1024) (155/16384) (by norm_num) hx17
  have hc17r : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333032741/2500000000) := cos_encl2 _ (1755/1024) (isub (-759735287/5000000000) (-333032741/2500000000) (imul_py (-1425832673/10000000000) (-285153773/2000000000) pt255.1 hd17.1 (by norm_num)) (imul_px (-93637901/10000000000) (93637901/10000000000) pt255.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911317123/10000000000) := sin_encl2 _ (1755/1024) (iadd (9883896157/10000000000) (9911317123/10000000000) (imul_nn (395895407/400000000) (1979565621/2000000000) pt255.2 hd17.1 (by norm_num)) (imul_nx (-6744509/5000000000) (6744509/5000000000) pt255.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-333032741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9911317123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-86212339/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-73928287/2500000000) := imul_px (-86212339/2500000000) (-73928287/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (137129819/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2249409357/10000000000) := imul_nn (137129819/625000000) (2249409357/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2514554189/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (875337221/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2694237039/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3666345751/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp228 rp229 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8236547879891357029/204800000000000000) := imul_nn (10290807347516208149/256000000000000000) (8236547879891357029/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310281/524288) (1320375/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2569/1024) (5047/524288) (by norm_num) hx18
  have hc18r : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80064213/100000000) := cos_encl2 _ (2569/1024) (isub (-4060328677/5000000000) (-80064213/100000000) (imul_py (-8063726139/10000000000) (-1612670503/2000000000) pt256.1 hd18.1 (by norm_num)) (imul_px (-11386243/2000000000) (11386243/2000000000) pt256.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1198340549/2000000000) := sin_encl2 _ (2569/1024) (iadd (5836179601/10000000000) (1198340549/2000000000) (imul_nn (2956902081/5000000000) (739259773/1250000000) pt256.2 hd18.1 (by norm_num)) (imul_nx (-77624561/10000000000) (77624561/10000000000) pt256.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-80064213/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1198340549/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-357737723/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-431037061/2500000000) := imul_px (-357737723/2000000000) (-431037061/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (314199017/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1319756519/10000000000) := imul_nn (314199017/2500000000) (1319756519/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (362932787/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (694219/3906250) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3951033107/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (498610227/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp230 rp231 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20976551342460497581/512000000000000000) := imul_nn (83866455443570908017/2048000000000000000) (20976551342460497581/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (852309/262144) (857515/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6679/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916178513/10000000000) := cos_encl2 _ (6679/2048) (isub (-9940370593/10000000000) (-9916178513/10000000000) (imul_py (-9928519287/10000000000) (-9928029819/10000000000) pt257.1 hd19.1 (by norm_num)) (imul_nx (-5925653/5000000000) (5925653/5000000000) pt257.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1094880561/10000000000) := sin_encl2 _ (6679/2048) (iadd (-161514123/1250000000) (-1094880561/10000000000) (imul_py (-1193526193/10000000000) (-149183419/1250000000) pt257.2 hd19.1 (by norm_num)) (imul_nx (-98586791/10000000000) (98586791/10000000000) pt257.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9916178513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1094880561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2128409939/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-518735737/2500000000) := imul_px (-2128409939/10000000000) (-518735737/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-55332869/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-45820367/2000000000) := imul_px (-55332869/2000000000) (-45820367/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-280508873/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-74435577/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1837184381/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (951400087/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp232 rp233 h1 h2
  have hx20r : (85327442347611494667/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170735769466713674791/4096000000000000000) := imul_nn (85327442347611494667/2048000000000000000) (170735769466713674791/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2078631/524288) (2089049/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (2035/512) (5209/524288) (by norm_num) hx20
  have hc20r : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6652615379/10000000000) := cos_encl2 _ (2035/512) (isub (-6799983813/10000000000) (-6652615379/10000000000) (imul_py (-840808199/1250000000) (-8407667/12500000) pt258.1 hd20.1 (by norm_num)) (imul_nx (-73518221/10000000000) (73518221/10000000000) pt258.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7332444021/10000000000) := sin_encl2 _ (2035/512) (iadd (-746646921/1000000000) (-7332444021/10000000000) (imul_py (-924954903/1250000000) (-7399274007/10000000000) pt258.2 hd20.1 (by norm_num)) (imul_nx (-33414993/5000000000) (33414993/5000000000) pt258.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6652615379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7332444021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1417425549/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-677313731/5000000000) := imul_px (-1417425549/10000000000) (-677313731/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-194543923/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-149305641/1000000000) := imul_px (-194543923/1250000000) (-149305641/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1409984957/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-165236977/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1059008689/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (130557761/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp234 rp235 h1 h2
  have hx21r : (86717132593649426323/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1084477920582638561/25600000000000000) := imul_nn (86717132593649426323/2048000000000000000) (1084477920582638561/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4868783/1048576) (4889937/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4765/1024) (10577/1048576) (by norm_num) hx21
  have hc21r : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244809499/5000000000) := cos_encl2 _ (4765/1024) (isub (-138207491/2000000000) (-244809499/5000000000) (imul_py (-147585811/2500000000) (-590313209/10000000000) pt259.1 hd21.1 (by norm_num)) (imul_nx (-100694211/10000000000) (100694211/10000000000) pt259.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9976096881/10000000000) := sin_encl2 _ (4765/1024) (iadd (-312141073/312500000) (-9976096881/10000000000) (imul_py (-1996511907/2000000000) (-4991025841/5000000000) pt259.2 hd21.1 (by norm_num)) (imul_nx (-5954801/10000000000) (5954801/10000000000) pt259.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-244809499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9976096881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-140411509/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-48573449/5000000000) := imul_px (-140411509/10000000000) (-48573449/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2029560561/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-247423729/1250000000) := imul_px (-2029560561/10000000000) (-247423729/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-2960381423/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-437379167/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (88456817/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1284554193/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp236 rp237 h1 h2
  have hx22r : (88042162198978055159/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176167782544301626509/4096000000000000000) := imul_nn (88042162198978055159/2048000000000000000) (176167782544301626509/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5546943/1048576) (5568577/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10855/2048) (10817/1048576) (by norm_num) hx22
  have hc22r : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2816010243/5000000000) := cos_encl2 _ (10855/2048) (isub (5460047223/10000000000) (2816010243/5000000000) (imul_nn (5545886301/10000000000) (173318169/312500000) pt260.1 hd22.1 (by norm_num)) (imul_nx (-42919539/5000000000) (42919539/5000000000) pt260.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263393341/10000000000) := sin_encl2 _ (10855/2048) (iadd (-2094565937/2500000000) (-8263393341/10000000000) (imul_py (-4160524961/5000000000) (-8320607167/10000000000) pt260.2 hd22.1 (by norm_num)) (imul_px (-28606913/5000000000) (28606913/5000000000) pt260.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (2816010243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8263393341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (132112517/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (558419039/5000000000) := imul_nn (132112517/1250000000) (558419039/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-83071111/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-799771613/5000000000) := imul_px (-83071111/500000000) (-799771613/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1903481287/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-63267859/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1572965403/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-314989033/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp238 rp239 h1 h2
  have hx23r : (44654140876141545749/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178701221848501168671/4096000000000000000) := imul_nn (44654140876141545749/1024000000000000000) (178701221848501168671/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6195451/1048576) (6217477/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6061/1024) (11013/1048576) (by norm_num) hx23
  have hc23r : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381362899/10000000000) := cos_encl2 _ (6061/1024) (isub (4653008617/5000000000) (9381362899/10000000000) (imul_nn (1868686477/2000000000) (2335986937/2500000000) pt261.1 hd23.1 (by norm_num)) (imul_nx (-37415151/10000000000) (37415151/10000000000) pt261.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-866014571/2500000000) := sin_encl2 _ (6061/1024) (iadd (-1830265141/5000000000) (-866014571/2500000000) (imul_py (-142495701/400000000) (-3562196041/10000000000) pt261.2 hd23.1 (by norm_num)) (imul_px (-98137757/10000000000) (98137757/10000000000) pt261.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9381362899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-866014571/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (219915407/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (363510411/2000000000) := imul_nn (219915407/1250000000) (363510411/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-709193793/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-654887923/10000000000) := imul_px (-709193793/10000000000) (-654887923/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-144158031/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (236974693/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-570539799/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-242469239/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp294 rp295 h1 h2
  have hx24r : (90520507249773629483/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181126821953071609099/4096000000000000000) := imul_nn (90520507249773629483/2048000000000000000) (181126821953071609099/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (227489/1048576) (249695/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (233/1024) (11103/1048576) (by norm_num) hx24
  have hc24r : (1943562551/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2441532697/2500000000) := cos_encl2 _ (233/1024) (isub (1943562551/2000000000) (2441532697/2500000000) (imul_nn (9741698697/10000000000) (4871122423/5000000000) pt262.1 hd24.1 (by norm_num)) (imul_px (-11942971/5000000000) (11942971/5000000000) pt262.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (16816589/78125000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358964217/10000000000) := sin_encl2 _ (233/1024) (iadd (16816589/78125000) (2358964217/10000000000) (imul_nn (1127840287/5000000000) (451161407/2000000000) pt262.2 hd24.1 (by norm_num)) (imul_px (-51578591/5000000000) (51578591/5000000000) pt262.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1943562551/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (2441532697/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (16816589/78125000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2358964217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1796101723/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (9252063/50000000) := imul_nn (1796101723/10000000000) (9252063/50000000) hp24 hc24 (by norm_num)
  have hi24 : (198920841/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (446958699/10000000000) := imul_nn (198920841/5000000000) (446958699/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (412985923/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (607057213/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-942158757/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-522918257/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp296 rp297 h1 h2
  have hx25r : (11460405014961756581/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (183453389886764559307/4096000000000000000) := imul_nn (11460405014961756581/256000000000000000) (183453389886764559307/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (822799/1048576) (845297/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1629/2048) (11249/1048576) (by norm_num) hx25
  have hc25r : (3461451529/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7076532371/10000000000) := cos_encl2 _ (1629/2048) (isub (3461451529/5000000000) (7076532371/10000000000) (imul_nn (6999516313/10000000000) (1749979779/2500000000) pt263.1 hd25.1 (by norm_num)) (imul_px (-15322651/2000000000) (15322651/2000000000) pt263.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1766500613/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (360830101/500000000) := sin_encl2 _ (1629/2048) (iadd (1766500613/2500000000) (360830101/500000000) (imul_nn (7141096761/10000000000) (7141507711/10000000000) pt263.2 hd25.1 (by norm_num)) (imul_px (-75094309/10000000000) (75094309/10000000000) pt263.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (3461451529/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (7076532371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1766500613/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (360830101/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (313020167/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (164057697/1250000000) := imul_nn (313020167/2500000000) (164057697/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (255592343/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1338439841/10000000000) := imul_nn (255592343/2000000000) (1338439841/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (72600609/250000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4347747641/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-606355799/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (50970099/625000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3048387/16777216) := rpow_mid 26 (by norm_num) rp298 rp299 h1 h2
  have hx26r : (92800363692438955371/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (185688695991509560333/4096000000000000000) := imul_nn (92800363692438955371/2048000000000000000) (185688695991509560333/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1394999/1048576) (1417929/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2747/2048) (11465/1048576) (by norm_num) hx26
  have hc26r : (1084089479/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1190629699/5000000000) := cos_encl2 _ (2747/2048) (isub (1084089479/5000000000) (1190629699/5000000000) (imul_nn (227465119/1000000000) (1137393583/5000000000) pt266.1 hd26.1 (by norm_num)) (imul_px (-13309029/1250000000) (13309029/1250000000) pt266.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4856188103/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9762702767/10000000000) := sin_encl2 _ (2747/2048) (iadd (4856188103/5000000000) (9762702767/10000000000) (imul_nn (9737248447/10000000000) (4868915263/5000000000) pt266.2 hd26.1 (by norm_num)) (imul_px (-24872241/10000000000) (24872241/10000000000) pt266.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (1084089479/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (1190629699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4856188103/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9762702767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (48006511/1250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (27041883/625000000) := imul_nn (48006511/1250000000) (27041883/625000000) hp26 hc26 (by norm_num)
  have hi26 : (1720364619/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (354772761/2000000000) := imul_nn (1720364619/10000000000) (354772761/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (102752389/312500000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4780417769/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (55700441/500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2589385389/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-569541961/2500000000) (-308257167/2000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (15493317001/10000000000) (18014751157/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (624084643/625000000) (351544479/312500000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (4640100689/2000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (45737639807/10000000000) := iadd (4640100689/2000000000) (45737639807/10000000000) (iadd (13215149157/10000000000) (34488216479/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (45729629623/10000000000) (66516198709/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-49360159/400000000) (-261095817/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (22364740047/5000000000) (4612045893/1000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (131362327/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (2302072259/1000000000) := isub (131362327/10000000000) (2302072259/1000000000) (isub (46251821257/10000000000) (16937550671/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-103097179/5000000000) (-5625763/312500000) hM hr26 (by norm_num)
  have u2 := imul_nn (5981585137/2500000000) (12341042461/5000000000) hT hi26 (by norm_num)
  have hY := iadd (2372014619/1000000000) (12251030253/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (213651477/400000000) (1505076209/2500000000) hT hr26 (by norm_num)
  have v2 := imul_py (-84535697/1000000000) (-161284183/2000000000) hM hi26 (by norm_num)
  have hYI := isub (19211587/31250000) (3432830903/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-242326378897/1250000000) (-1936698935031/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6519241333/10000000000) (8696441651/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-83877908301/10000000000) (-37189663491/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (1121547213/10000000000) (385657577/2500000000) hwi hi26 (by norm_num)
  have hZ := iadd (-646534071/78125000) (-36418348337/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (31296603/1250000000) (376269053/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-171941597009/5000000000) (-83295708137/2500000000) hw hi26 (by norm_num)
  have hZI := isub (83358301343/2500000000) (344259463071/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2671057111/2500000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (16822057881/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-446554481/2000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (4210052877/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2671057111/2500000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (67/128) (17/32) (56993/4096) (3048387/16777216) (2671057111/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp196 rp197 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-848704233/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1686487769/2500000000) := imul_px (-848704233/1250000000) (-1686487769/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-154859111/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1509262199/10000000000) := imul_px (-154859111/1000000000) (-1509262199/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (401295767/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (813512231/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-154859111/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1509262199/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp198 rp199 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-643845871/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5090091247/10000000000) := imul_px (-643845871/1250000000) (-5090091247/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1122815681/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2302747413/10000000000) := imul_nn (1122815681/5000000000) (2302747413/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-30318763/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1836042323/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (174260063/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (396742607/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp200 rp201 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (431361813/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2189839531/5000000000) := imul_nn (431361813/1000000000) (2189839531/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1019182801/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2100578289/10000000000) := imul_nn (1019182801/5000000000) (2100578289/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1186608649/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2543636739/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1367702927/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2894063503/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp202 rp203 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3962065669/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-973511103/2500000000) := imul_px (-3962065669/10000000000) (-973511103/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-346236813/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1666859033/10000000000) := imul_px (-346236813/2000000000) (-1666859033/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1588848371/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1350407673/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1004221789/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (122720447/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp204 rp205 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (29546057/78125000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3844336731/10000000000) := imul_nn (29546057/78125000) (3844336731/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-392181593/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-145680477/2000000000) := imul_px (-392181593/5000000000) (-145680477/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (87721877/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1246964529/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (219858603/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (99760417/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp206 rp207 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-339367121/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1294259131/10000000000) := imul_px (-339367121/2500000000) (-1294259131/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3295803137/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3363624387/10000000000) := imul_nn (3295803137/10000000000) (3363624387/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (835578441/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1199669927/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (175783087/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (482803309/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp208 rp209 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2660969647/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-647478097/2500000000) := imul_px (-2660969647/10000000000) (-647478097/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-420005473/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-126899723/625000000) := imul_px (-420005473/2000000000) (-126899723/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-912695603/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1390242461/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (453003/3200000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (229003863/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp210 rp211 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2069670331/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1070021779/5000000000) := imul_nn (2069670331/10000000000) (1070021779/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-472898883/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2293557543/10000000000) := imul_px (-472898883/2000000000) (-2293557543/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1954233/80000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (749801097/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-23721501/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-461526639/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp212 rp213 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2363622599/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2434021573/10000000000) := imul_nn (2363622599/10000000000) (2434021573/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (343213517/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (35696993/200000000) := imul_nn (343213517/2000000000) (35696993/200000000) hp10 hs10 (by norm_num)
  have hS10 : (651975431/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (318382267/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (153441509/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1323323011/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp214 rp215 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1094621299/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1033267967/10000000000) := imul_px (-1094621299/10000000000) (-1033267967/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (516587981/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (331107369/1250000000) := imul_nn (516587981/2000000000) (331107369/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (60531217/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2150554703/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (67002949/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3972181963/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp216 rp217 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2723075271/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1334732961/5000000000) := imul_px (-2723075271/10000000000) (-1334732961/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-47135343/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-24213879/5000000000) := imul_px (-47135343/5000000000) (-24213879/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-604897423/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-518911219/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (813969191/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (784750841/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp218 rp219 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1109688977/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-104731091/1000000000) := imul_px (-1109688977/10000000000) (-104731091/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1191595703/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2317320561/10000000000) := imul_px (-1191595703/5000000000) (-2317320561/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2319483823/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1566222129/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (436342679/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (401608411/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp220 rp221 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1373997027/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1438950757/10000000000) := imul_nn (1373997027/10000000000) (1438950757/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2084395449/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-403482499/2000000000) := imul_px (-2084395449/10000000000) (-403482499/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-236371699/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-31817843/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1211710091/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-410978851/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp222 rp223 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1186024957/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2423304839/10000000000) := imul_nn (1186024957/5000000000) (2423304839/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-45756069/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-726491/5000000000) := imul_px (-45756069/10000000000) (-726491/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (713281559/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2296033467/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-15718327/125000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-412431833/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp224 rp225 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1428953049/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1493587171/10000000000) := imul_nn (1428953049/10000000000) (1493587171/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1766225907/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (229001181/1250000000) := imul_nn (1766225907/10000000000) (229001181/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (2855516167/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1894810319/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (508759747/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (283915523/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp226 rp227 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-96540823/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-168362091/5000000000) := imul_px (-96540823/2500000000) (-168362091/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2187483359/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1121686067/5000000000) := imul_nn (2187483359/10000000000) (1121686067/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (19754823/80000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (431612057/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1348121553/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3662949749/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp228 rp229 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-226606977/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-874195969/5000000000) := imul_px (-226606977/1250000000) (-874195969/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (48930139/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (642976043/5000000000) := imul_nn (48930139/400000000) (642976043/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (656497059/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (852252259/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3919496581/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (989780367/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp230 rp231 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2123538867/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-41388809/200000000) := imul_px (-2123538867/10000000000) (-41388809/200000000) hp19 hc19 (by norm_num)
  have hi19 : (-316896681/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-268811879/10000000000) := imul_px (-316896681/10000000000) (-268811879/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-91690113/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-91233983/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (36025999/100000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1170022489/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp232 rp233 h1 h2
  have hx20r : (170735769466608921657/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (8540832711904982837/204800000000000000) := imul_nn (170735769466608921657/4096000000000000000) (8540832711904982837/204800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (130551/32768) (131209/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (2045/512) (329/32768) (by norm_num) hx20
  have hc20r : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6504736681/10000000000) := cos_encl2 _ (2045/512) (isub (-3328133461/5000000000) (-6504736681/10000000000) (imul_py (-6580667647/10000000000) (-1645083989/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-3023971/400000000) (3023971/400000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373157227/500000000) := sin_encl2 _ (2045/512) (iadd (-1519133519/2000000000) (-373157227/500000000) (imul_py (-1882398957/2500000000) (-7529216307/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-66071767/10000000000) (66071767/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6504736681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-373157227/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-69373421/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-662257957/5000000000) := imul_px (-69373421/500000000) (-662257957/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1583282197/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1519670081/10000000000) := imul_px (-1583282197/10000000000) (-1519670081/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-713627557/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-844725923/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2019317703/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (25283359/80000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp234 rp235 h1 h2
  have hx21r : (173516467293117359633/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (54249584187200227/1280000000000000) := imul_nn (173516467293117359633/4096000000000000000) (54249584187200227/1280000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1222455/262144) (1227721/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9571/2048) (2633/262144) (by norm_num) hx21
  have hc21r : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29000803/1000000000) := cos_encl2 _ (9571/2048) (isub (-245378273/5000000000) (-29000803/1000000000) (imul_py (-78078427/2000000000) (-390372441/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-100364411/10000000000) (100364411/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987951621/10000000000) := sin_encl2 _ (9571/2048) (iadd (-9996297931/10000000000) (-9987951621/10000000000) (imul_py (-4996188397/5000000000) (-4995936379/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-3921137/10000000000) (3921137/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-29000803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9987951621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-19943309/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-14385359/2500000000) := imul_px (-19943309/2000000000) (-14385359/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-406228421/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-198174197/1000000000) := imul_px (-406228421/2000000000) (-198174197/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2954226773/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-873496641/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-5912201/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (235735581/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp236 rp237 h1 h2
  have hx22r : (176167782544196759389/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (8812562034527116263/204800000000000000) := imul_nn (176167782544196759389/4096000000000000000) (8812562034527116263/204800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1392141/262144) (1397491/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (10897/2048) (2675/262144) (by norm_num) hx22
  have hc22r : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5799381943/10000000000) := cos_encl2 _ (10897/2048) (isub (2815809977/5000000000) (5799381943/10000000000) (imul_nn (2857676079/5000000000) (5715649739/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-20933051/2500000000) (20933051/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4073408303/5000000000) := sin_encl2 _ (10897/2048) (iadd (-4131946203/5000000000) (-4073408303/5000000000) (imul_py (-4102784057/5000000000) (-4102570449/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-14581073/2500000000) (14581073/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5799381943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4073408303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (136263929/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (230005221/2000000000) := imul_nn (136263929/1250000000) (230005221/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-409685553/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1576977493/10000000000) := imul_px (-409685553/2500000000) (-1576977493/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1864115341/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-596967177/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-825283307/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-99574897/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp238 rp239 h1 h2
  have hx23r : (89350610924198122279/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (8939294009616563997/204800000000000000) := imul_nn (89350610924198122279/2048000000000000000) (8939294009616563997/204800000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1554281/262144) (1559703/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (3041/512) (2711/262144) (by norm_num) hx23
  have hc23r : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4724943181/5000000000) := cos_encl2 _ (3041/512) (isub (9379679529/10000000000) (4724943181/5000000000) (imul_nn (9414531211/10000000000) (235375867/250000000) pt269.1 hd23.1 (by norm_num)) (imul_nx (-17425841/5000000000) (17425841/5000000000) pt269.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3272485783/10000000000) := sin_encl2 _ (3041/512) (iadd (-866849969/2500000000) (-3272485783/10000000000) (imul_py (-421254117/1250000000) (-3369852723/10000000000) pt269.2 hd23.1 (by norm_num)) (imul_px (-4868347/500000000) (4868347/500000000) pt269.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4724943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3272485783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (443312319/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (5721337/31250000) := imul_nn (443312319/2500000000) (5721337/31250000) hp23 hc23 (by norm_num)
  have hi23 : (-83972071/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-123734143/2000000000) := imul_px (-83972071/1250000000) (-123734143/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-18173213/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1233860663/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1161171591/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1016970303/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp294 rp295 h1 h2
  have hx24r : (181126821952966627993/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (9060631470324551393/204800000000000000) := imul_nn (181126821952966627993/4096000000000000000) (9060631470324551393/204800000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (124777/524288) (135831/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (509/2048) (5527/524288) (by norm_num) hx24
  have hc24r : (4833133923/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (971866937/1000000000) := cos_encl2 _ (509/2048) (isub (4833133923/5000000000) (971866937/1000000000) (imul_nn (4846099657/5000000000) (4846368951/5000000000) pt270.1 hd24.1 (by norm_num)) (imul_px (-6482867/2500000000) (6482867/2500000000) pt270.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1178763589/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2562023919/10000000000) := sin_encl2 _ (509/2048) (iadd (1178763589/5000000000) (2562023919/10000000000) (imul_nn (1229853603/5000000000) (2459843891/10000000000) pt270.2 hd24.1 (by norm_num)) (imul_px (-25545007/2500000000) (25545007/2500000000) pt270.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4833133923/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (971866937/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1178763589/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2562023919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (893287449/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (184141997/1000000000) := imul_nn (893287449/5000000000) (184141997/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (217865827/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (121358229/2500000000) := imul_nn (217865827/5000000000) (121358229/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (1695708833/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3075280633/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-235826441/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-531537387/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp296 rp297 h1 h2
  have hx25r : (22931673735832440151/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (9177014976701801249/204800000000000000) := imul_nn (22931673735832440151/512000000000000000) (9177014976701801249/204800000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (845281/1048576) (867871/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1673/2048) (11295/1048576) (by norm_num) hx25
  have hc25r : (1691489729/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3461706633/5000000000) := cos_encl2 _ (1673/2048) (isub (1691489729/2500000000) (3461706633/5000000000) (imul_nn (427780471/625000000) (3422442323/5000000000) pt271.1 hd25.1 (by norm_num)) (imul_px (-3926431/500000000) (3926431/500000000) pt271.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (7216082567/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3681984153/5000000000) := sin_encl2 _ (1673/2048) (iadd (7216082567/10000000000) (3681984153/5000000000) (imul_nn (7289813963/10000000000) (729023691/1000000000) pt271.2 hd25.1 (by norm_num)) (imul_px (-18432849/2500000000) (18432849/2500000000) pt271.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1691489729/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (3461706633/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (7216082567/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (3681984153/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (24473913/200000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1284063071/10000000000) := imul_nn (24473913/200000000) (1284063071/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1305105301/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (136577139/1000000000) := imul_nn (1305105301/10000000000) (136577139/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (2919404483/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (544917963/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-581506227/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (834234003/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3048387/16777216) := rpow_mid 26 (by norm_num) rp298 rp299 h1 h2
  have hx26r : (185688695991404465241/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (9288833229901808231/204800000000000000) := imul_nn (185688695991404465241/4096000000000000000) (9288833229901808231/204800000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1417519/1048576) (1440465/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2791/2048) (11473/1048576) (by norm_num) hx26
  have hc26r : (978943417/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (434424743/2000000000) := cos_encl2 _ (2791/2048) (isub (978943417/5000000000) (434424743/2000000000) (imul_nn (516235867/2500000000) (2065067081/10000000000) pt272.1 hd26.1 (by norm_num)) (imul_px (-53528317/5000000000) (53528317/5000000000) pt272.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9761271223/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9807046791/10000000000) := sin_encl2 _ (2791/2048) (iadd (9761271223/10000000000) (9807046791/10000000000) (imul_nn (4891933083/5000000000) (1223056481/1250000000) pt272.2 hd26.1 (by norm_num)) (imul_px (-22594943/10000000000) (22594943/10000000000) pt272.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (978943417/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (434424743/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9761271223/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9807046791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (346802797/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (98667647/2500000000) := imul_nn (346802797/10000000000) (98667647/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (34580509/200000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (890960513/5000000000) := imul_nn (34580509/200000000) (890960513/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (40827591/125000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1188503573/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1147519223/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2616155029/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2912779/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1494379/8388608) := rpow_mid 27 (by norm_num) rp300 rp301 h1 h2
  have hx27r : (23479953813016358039/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (9396430904980907879/204800000000000000) := imul_nn (23479953813016358039/512000000000000000) (9396430904980907879/204800000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1967829/1048576) (1990955/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1933/1024) (11563/1048576) (by norm_num) hx27
  have hc27r : (-3220997049/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1505621343/5000000000) := cos_encl2 _ (1933/1024) (isub (-3220997049/10000000000) (-1505621343/5000000000) (imul_py (-3116214603/10000000000) (-779006283/2500000000) pt273.1 hd27.1 (by norm_num)) (imul_px (-52391223/5000000000) (52391223/5000000000) pt273.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (2366780499/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (381457073/400000000) := sin_encl2 _ (1933/1024) (iadd (2366780499/2500000000) (381457073/400000000) (imul_nn (4750742771/5000000000) (9502063279/10000000000) pt273.2 hd27.1 (by norm_num)) (imul_nx (-17181773/5000000000) (17181773/5000000000) pt273.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-3220997049/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1505621343/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (2366780499/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (381457073/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-143450211/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-522797373/10000000000) := imul_px (-143450211/2500000000) (-522797373/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1643635877/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (13590847/80000000) := imul_nn (1643635877/10000000000) (13590847/80000000) hp27 hs27 (by norm_num)
  have hS27 : (673101609/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (4231216919/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (27911551/100000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (539376363/1250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2857043/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1466201/8388608) := rpow_mid 28 (by norm_num) rp302 rp303 h1 h2
  have hx28r : (94956165824180743097/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1187514382314009063/25600000000000000) := imul_nn (94956165824180743097/2048000000000000000) (1187514382314009063/25600000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1249385/524288) (1260951/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (4903/2048) (5783/524288) (by norm_num) hx28
  have hc28r : (-3704278561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3629067383/5000000000) := cos_encl2 _ (4903/2048) (isub (-3704278561/5000000000) (-3629067383/5000000000) (imul_py (-1466713801/2000000000) (-7333122883/10000000000) pt276.1 hd28.1 (by norm_num)) (imul_px (-74988117/10000000000) (74988117/10000000000) pt276.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (419820887/625000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (214979037/312500000) := sin_encl2 _ (4903/2048) (iadd (419820887/625000000) (214979037/312500000) (imul_nn (849753113/1250000000) (849804809/1250000000) pt276.2 hd28.1 (by norm_num)) (imul_nx (-10111339/1250000000) (10111339/1250000000) pt276.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-3704278561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3629067383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (419820887/625000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (214979037/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-80931439/625000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-154501223/1250000000) := imul_px (-80931439/625000000) (-154501223/1250000000) hp28 hc28 (by norm_num)
  have hi28 : (228776231/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (240480407/2000000000) := imul_nn (228776231/2000000000) (240480407/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (349375853/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (599041427/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (787007251/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5517412939/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2804275/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2879031/16777216) := rpow_mid 29 (by norm_num) rp304 rp305 h1 h2
  have hx29r : (23989036404795649663/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (76801283290352049/1638400000000000) := imul_nn (23989036404795649663/512000000000000000) (76801283290352049/1638400000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1505311/524288) (1517025/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (5903/2048) (5857/524288) (by norm_num) hx29
  have hc29r : (-4847209133/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636534407/10000000000) := cos_encl2 _ (5903/2048) (isub (-4847209133/5000000000) (-9636534407/10000000000) (imul_py (-9665777907/10000000000) (-4832587383/5000000000) pt279.1 hd29.1 (by norm_num)) (imul_px (-28640359/10000000000) (28640359/10000000000) pt279.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1227797691/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2671714761/10000000000) := sin_encl2 _ (5903/2048) (iadd (1227797691/5000000000) (2671714761/10000000000) (imul_nn (2563575083/10000000000) (128186753/500000000) pt279.2 hd29.1 (by norm_num)) (imul_nx (-107979701/10000000000) (107979701/10000000000) pt279.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-4847209133/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9636534407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1227797691/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (2671714761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1663597269/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-201340709/1250000000) := imul_px (-1663597269/10000000000) (-201340709/1250000000) hp29 hc29 (by norm_num)
  have hi29 : (410447403/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (18339037/400000000) := imul_nn (410447403/10000000000) (18339037/400000000) hp29 hs29 (by norm_num)
  have hS29 : (-266093857/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (1384481463/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2172741829/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (186746527/312500000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-164947987/2500000000) (63405177/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (60464392119/10000000000) (1663794839/200000000) hT hI29 (by norm_num)
  have e3 := icmul (-48244320801/10000000000) (-5838880561/1250000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (1156027937/1000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (4575688477/1250000000) := iadd (1156027937/1000000000) (4575688477/1250000000) (iadd (59804600171/10000000000) (5207284519/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3704265559/10000000000) (4818306459/2500000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2847884537/10000000000) (-254618183/1250000000) hM hI29 (by norm_num)
  have f3 := icmul (11902974687/10000000000) (531832073/400000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-11689939/7812500) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (5109067843/5000000000) := isub (-11689939/7812500) (5109067843/5000000000) (isub (-333464019/2000000000) (22121110373/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (377513829/5000000000) (396404037/5000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (228443641/400000000) (1595599197/2500000000) hT hi29 (by norm_num)
  have hY := iadd (6466118683/10000000000) (3587602431/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23158768623/10000000000) (-11206065457/5000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-109246217/5000000000) (-9619861/500000000) hM hi29 (by norm_num)
  have hYI := isub (-22966371403/10000000000) (-277420481/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-970222935677/5000000000) (-969266453087/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6522331237/10000000000) (2175140381/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (312244471799/10000000000) (322812045223/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (267707391/10000000000) (1994499/50000000) hwi hi29 (by norm_num)
  have hZ := iadd (31251217919/1000000000) (323210945023/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4523197/31250000) (-262642159/2500000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-88964771579/10000000000) (-4972911231/625000000) hw hi29 (by norm_num)
  have hZI := isub (4882447291/625000000) (87914202943/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4435350221/5000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (34301215559/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-728364469/2000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (2744243551/1250000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4435350221/5000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (67/128) (17/32) (14255/1024) (2879031/16777216) (4435350221/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

end RB2_H_c37
end EM

#print axioms EM.RB2_H_c37.tile0
#print axioms EM.RB2_H_c37.tile1
#print axioms EM.RB2_H_c37.tile2
#print axioms EM.RB2_H_c37.tile3
#print axioms EM.RB2_H_c37.tile4
#print axioms EM.RB2_H_c37.tile5
#print axioms EM.RB2_H_c37.tile6
#print axioms EM.RB2_H_c37.tile7
#print axioms EM.RB2_H_c37.tile8
#print axioms EM.RB2_H_c37.tile9
