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
namespace RB2_H_c39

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

theorem pt0 : ((-9712801169/10000000000) ≤ Real.cos (3463/1024) ∧ Real.cos (3463/1024) ≤ (-607050073/625000000)) ∧ ((-2379389303/10000000000) ≤ Real.sin (3463/1024) ∧ Real.sin (3463/1024) ≤ (-1189694651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9252314127/10000000000) ≤ Real.cos (5637/2048) ∧ Real.cos (5637/2048) ≤ (-4626157063/5000000000)) ∧ ((237127037/625000000) ≤ Real.sin (5637/2048) ∧ Real.sin (5637/2048) ≤ (3794032593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1773105159/2000000000) ≤ Real.cos (985/2048) ∧ Real.cos (985/2048) ≤ (2216381449/2500000000)) ∧ ((4626278457/10000000000) ≤ Real.sin (985/2048) ∧ Real.sin (985/2048) ≤ (2313139229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9001456717/10000000000) ≤ Real.cos (7357/2048) ∧ Real.cos (7357/2048) ≤ (-2250364179/2500000000)) ∧ ((-2177944959/5000000000) ≤ Real.sin (7357/2048) ∧ Real.sin (7357/2048) ≤ (-4355889917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9890060029/10000000000) ≤ Real.cos (3141/512) ∧ Real.cos (3141/512) ≤ (989006003/1000000000)) ∧ ((-73937687/500000000) ≤ Real.sin (3141/512) ∧ Real.sin (3141/512) ≤ (-1478753739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2085173119/5000000000) ≤ Real.cos (2049/1024) ∧ Real.cos (2049/1024) ≤ (-4170346237/10000000000)) ∧ ((9088905999/10000000000) ≤ Real.sin (2049/1024) ∧ Real.sin (2049/1024) ≤ (4544453/5000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-234691787/312500000) ≤ Real.cos (7911/2048) ∧ Real.cos (7911/2048) ≤ (-7510137183/10000000000)) ∧ ((-3301433003/5000000000) ≤ Real.sin (7911/2048) ∧ Real.sin (7911/2048) ≤ (-1320573201/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1781122643/2500000000) ≤ Real.cos (11275/2048) ∧ Real.cos (11275/2048) ≤ (7124490573/10000000000)) ∧ ((-438577397/625000000) ≤ Real.sin (11275/2048) ∧ Real.sin (11275/2048) ≤ (-7017238351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((3851750611/5000000000) ≤ Real.cos (177/256) ∧ Real.cos (177/256) ≤ (7703501223/10000000000)) ∧ ((6376211171/10000000000) ≤ Real.sin (177/256) ∧ Real.sin (177/256) ≤ (1594052793/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9957888081/10000000000) ≤ Real.cos (3311/1024) ∧ Real.cos (3311/1024) ≤ (-124473601/125000000)) ∧ ((-229192193/2500000000) ≤ Real.sin (3311/1024) ∧ Real.sin (3311/1024) ≤ (-916768771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-354874293/1000000000) ≤ Real.cos (2227/512) ∧ Real.cos (2227/512) ≤ (-3548742929/10000000000)) ∧ ((-4674570131/5000000000) ≤ Real.sin (2227/512) ∧ Real.sin (2227/512) ≤ (-9349140261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6213178951/10000000000) ≤ Real.cos (689/128) ∧ Real.cos (689/128) ≤ (776647369/1250000000)) ∧ ((-7835585959/10000000000) ≤ Real.sin (689/128) ∧ Real.sin (689/128) ≤ (-3917792979/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4990389447/5000000000) ≤ Real.cos (127/2048) ∧ Real.cos (127/2048) ≤ (1996155779/2000000000)) ∧ ((24788793/400000000) ≤ Real.sin (127/2048) ∧ Real.sin (127/2048) ≤ (309859913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((228780381/400000000) ≤ Real.cos (985/1024) ∧ Real.cos (985/1024) ≤ (2859754763/5000000000)) ∧ ((8202878201/10000000000) ≤ Real.sin (985/1024) ∧ Real.sin (985/1024) ≤ (4101439101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2341387311/10000000000) ≤ Real.cos (3701/2048) ∧ Real.cos (3701/2048) ≤ (-234138731/1000000000)) ∧ ((9722031961/10000000000) ≤ Real.sin (3701/2048) ∧ Real.sin (3701/2048) ≤ (4861015981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4883472303/5000000000) ≤ Real.cos (6877/2048) ∧ Real.cos (6877/2048) ≤ (-1953388921/2000000000)) ∧ ((-1073172059/5000000000) ≤ Real.sin (6877/2048) ∧ Real.sin (6877/2048) ≤ (-2146344117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-5965108703/10000000000) ≤ Real.cos (4171/1024) ∧ Real.cos (4171/1024) ≤ (-2982554351/5000000000)) ∧ ((-8026049973/10000000000) ≤ Real.sin (4171/1024) ∧ Real.sin (4171/1024) ≤ (-2006512493/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((410174781/10000000000) ≤ Real.cos (9735/2048) ∧ Real.cos (9735/2048) ≤ (205087391/5000000000)) ∧ ((-2497896073/2500000000) ≤ Real.sin (9735/2048) ∧ Real.sin (9735/2048) ≤ (-9991584291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((3182511489/5000000000) ≤ Real.cos (1383/256) ∧ Real.cos (1383/256) ≤ (6365022979/10000000000)) ∧ ((-7712748051/10000000000) ≤ Real.sin (1383/256) ∧ Real.sin (1383/256) ≤ (-154254961/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((4830387593/5000000000) ≤ Real.cos (12333/2048) ∧ Real.cos (12333/2048) ≤ (9660775187/10000000000)) ∧ ((-2582522563/10000000000) ≤ Real.sin (12333/2048) ∧ Real.sin (12333/2048) ≤ (-1291261281/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((9452229051/10000000000) ≤ Real.cos (681/2048) ∧ Real.cos (681/2048) ≤ (2363057263/2500000000)) ∧ ((1632127903/5000000000) ≤ Real.sin (681/2048) ∧ Real.sin (681/2048) ≤ (3264255807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((1550388651/2500000000) ≤ Real.cos (1847/2048) ∧ Real.cos (1847/2048) ≤ (1240310921/2000000000)) ∧ ((980598673/1250000000) ≤ Real.sin (1847/2048) ∧ Real.sin (1847/2048) ≤ (1568957877/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((15220369/125000000) ≤ Real.cos (2967/2048) ∧ Real.cos (2967/2048) ≤ (1217629521/10000000000)) ∧ ((992559209/1000000000) ≤ Real.sin (2967/2048) ∧ Real.sin (2967/2048) ≤ (9925592091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-3929275529/10000000000) ≤ Real.cos (1011/512) ∧ Real.cos (1011/512) ≤ (-491159441/1250000000)) ∧ ((2298923577/2500000000) ≤ Real.sin (1011/512) ∧ Real.sin (1011/512) ≤ (9195694309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-3951006109/5000000000) ≤ Real.cos (5083/2048) ∧ Real.cos (5083/2048) ≤ (-7902012217/10000000000)) ∧ ((3064237381/5000000000) ≤ Real.sin (5083/2048) ∧ Real.sin (5083/2048) ≤ (6128474763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9855168037/10000000000) ≤ Real.cos (6085/2048) ∧ Real.cos (6085/2048) ≤ (-2463792009/2500000000)) ∧ ((1695777987/10000000000) ≤ Real.sin (6085/2048) ∧ Real.sin (6085/2048) ≤ (423944497/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 130 256 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((29:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3074743/16777216) :=
  rpow_hi 29 (by norm_num) (129/256) 129 256 (3074743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-9226162379/10000000000) ≤ Real.cos (5623/2048) ∧ Real.cos (5623/2048) ≤ (-4613081189/5000000000)) ∧ ((3857191693/10000000000) ≤ Real.sin (5623/2048) ∧ Real.sin (5623/2048) ≤ (1928595847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((4454031617/5000000000) ≤ Real.cos (483/1024) ∧ Real.cos (483/1024) ≤ (1781612647/2000000000)) ∧ ((4543832019/10000000000) ≤ Real.sin (483/1024) ∧ Real.sin (483/1024) ≤ (227191601/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((9872052191/10000000000) ≤ Real.cos (3135/512) ∧ Real.cos (3135/512) ≤ (308501631/312500000)) ∧ ((-398637173/2500000000) ≤ Real.sin (3135/512) ∧ Real.sin (3135/512) ≤ (-1594548691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((-4054626771/10000000000) ≤ Real.cos (509/256) ∧ Real.cos (509/256) ≤ (-405462677/1000000000)) ∧ ((9141116001/10000000000) ≤ Real.sin (509/256) ∧ Real.sin (509/256) ≤ (4570558001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-7599706043/10000000000) ≤ Real.cos (7883/2048) ∧ Real.cos (7883/2048) ≤ (-3799853021/5000000000)) ∧ ((-6499574453/10000000000) ≤ Real.sin (7883/2048) ∧ Real.sin (7883/2048) ≤ (-1624893613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((7020938309/10000000000) ≤ Real.cos (11245/2048) ∧ Real.cos (11245/2048) ≤ (702093831/1000000000)) ∧ ((-356042221/500000000) ≤ Real.sin (11245/2048) ∧ Real.sin (11245/2048) ≤ (-7120844419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((1559825991/2000000000) ≤ Real.cos (1385/2048) ∧ Real.cos (1385/2048) ≤ (1949782489/2500000000)) ∧ ((6258879447/10000000000) ≤ Real.sin (1385/2048) ∧ Real.sin (1385/2048) ≤ (782359931/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-2100693707/5000000000) ≤ Real.cos (4105/2048) ∧ Real.cos (4105/2048) ≤ (-4201387413/10000000000)) ∧ ((9074598823/10000000000) ≤ Real.sin (4105/2048) ∧ Real.sin (4105/2048) ≤ (1134324853/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((-99713669/100000000) ≤ Real.cos (6589/2048) ∧ Real.cos (6589/2048) ≤ (-9971366899/10000000000)) ∧ ((-189050613/2500000000) ≤ Real.sin (6589/2048) ∧ Real.sin (6589/2048) ≤ (-756202451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-3707992283/10000000000) ≤ Real.cos (8873/2048) ∧ Real.cos (8873/2048) ≤ (-1853996141/5000000000)) ∧ ((-9287130517/10000000000) ≤ Real.sin (8873/2048) ∧ Real.sin (8873/2048) ≤ (-2321782629/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((6078369233/10000000000) ≤ Real.cos (10989/2048) ∧ Real.cos (10989/2048) ≤ (3039184617/5000000000)) ∧ ((-3970309417/5000000000) ≤ Real.sin (10989/2048) ∧ Real.sin (10989/2048) ≤ (-7940618833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((9990345601/10000000000) ≤ Real.cos (45/1024) ∧ Real.cos (45/1024) ≤ (4995172801/5000000000)) ∧ ((219655847/5000000000) ≤ Real.sin (45/1024) ∧ Real.sin (45/1024) ≤ (87862339/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((1467679529/2500000000) ≤ Real.cos (483/512) ∧ Real.cos (483/512) ≤ (5870718117/10000000000)) ∧ ((809534859/1000000000) ≤ Real.sin (483/512) ∧ Real.sin (483/512) ≤ (8095348591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((-1080302683/5000000000) ≤ Real.cos (3663/2048) ∧ Real.cos (3663/2048) ≤ (-432121073/2000000000)) ∧ ((9763799693/10000000000) ≤ Real.sin (3663/2048) ∧ Real.sin (3663/2048) ≤ (4881899847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((-4245197437/5000000000) ≤ Real.cos (2647/1024) ∧ Real.cos (2647/1024) ≤ (-8490394873/10000000000)) ∧ ((5283293943/10000000000) ≤ Real.sin (2647/1024) ∧ Real.sin (2647/1024) ≤ (660411743/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((-9806044037/10000000000) ≤ Real.cos (3419/1024) ∧ Real.cos (3419/1024) ≤ (-2451511009/2500000000)) ∧ ((-1959974581/10000000000) ≤ Real.sin (3419/1024) ∧ Real.sin (3419/1024) ≤ (-97998729/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((42015823/2000000000) ≤ Real.cos (4847/1024) ∧ Real.cos (4847/1024) ≤ (52519779/2500000000)) ∧ ((-1999558619/2000000000) ≤ Real.sin (4847/1024) ∧ Real.sin (4847/1024) ≤ (-4998896547/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((124110481/200000000) ≤ Real.cos (5511/1024) ∧ Real.cos (5511/1024) ≤ (6205524051/10000000000)) ∧ ((-7841649779/10000000000) ≤ Real.sin (5511/1024) ∧ Real.sin (5511/1024) ≤ (-3920824889/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((9605785563/10000000000) ≤ Real.cos (12291/2048) ∧ Real.cos (12291/2048) ≤ (2401446391/2500000000)) ∧ ((-556017399/2000000000) ≤ Real.sin (12291/2048) ∧ Real.sin (12291/2048) ≤ (-1390043497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((9518677271/10000000000) ≤ Real.cos (319/1024) ∧ Real.cos (319/1024) ≤ (1189834659/1250000000)) ∧ ((122603641/400000000) ≤ Real.sin (319/1024) ∧ Real.sin (319/1024) ≤ (1532545513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((6368650839/10000000000) ≤ Real.cos (1803/2048) ∧ Real.cos (1803/2048) ≤ (159216271/250000000)) ∧ ((3854876343/5000000000) ≤ Real.sin (1803/2048) ∧ Real.sin (1803/2048) ≤ (7709752687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((715288627/5000000000) ≤ Real.cos (2923/2048) ∧ Real.cos (2923/2048) ≤ (286115451/2000000000)) ∧ ((4948571731/5000000000) ≤ Real.sin (2923/2048) ∧ Real.sin (2923/2048) ≤ (9897143463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt275 : ((-2436105781/2500000000) ≤ Real.cos (3449/1024) ∧ Real.cos (3449/1024) ≤ (-9744423123/10000000000)) ∧ ((-1123189431/5000000000) ≤ Real.sin (3449/1024) ∧ Real.sin (3449/1024) ≤ (-2246378861/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp276 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt278 : ((-4584336363/5000000000) ≤ Real.cos (5593/2048) ∧ Real.cos (5593/2048) ≤ (-366746909/400000000)) ∧ ((3991921899/10000000000) ≤ Real.sin (5593/2048) ∧ Real.sin (5593/2048) ≤ (39919219/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp279 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt281 : ((8988695749/10000000000) ≤ Real.cos (929/2048) ∧ Real.cos (929/2048) ≤ (35954783/40000000)) ∧ ((2191081281/5000000000) ≤ Real.sin (929/2048) ∧ Real.sin (929/2048) ≤ (4382162563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp282 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt284 : ((-9135148681/10000000000) ≤ Real.cos (1823/512) ∧ Real.cos (1823/512) ≤ (-228378717/250000000)) ∧ ((-2034026707/5000000000) ≤ Real.sin (1823/512) ∧ Real.sin (1823/512) ≤ (-4068053413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp285 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt287 : ((9831079549/10000000000) ≤ Real.cos (12491/2048) ∧ Real.cos (12491/2048) ≤ (196621591/200000000)) ∧ ((-915133173/5000000000) ≤ Real.sin (12491/2048) ∧ Real.sin (12491/2048) ≤ (-366053269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp288 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt290 : ((-3816733439/10000000000) ≤ Real.cos (4019/2048) ∧ Real.cos (4019/2048) ≤ (-1908366719/5000000000)) ∧ ((4621486391/5000000000) ≤ Real.sin (4019/2048) ∧ Real.sin (4019/2048) ≤ (9242972783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp291 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt293 : ((-7774565737/10000000000) ≤ Real.cos (7827/2048) ∧ Real.cos (7827/2048) ≤ (-971820717/1250000000)) ∧ ((-3144683117/5000000000) ≤ Real.sin (7827/2048) ∧ Real.sin (7827/2048) ≤ (-6289366233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp294 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt296 : ((681291191/1000000000) ≤ Real.cos (5593/1024) ∧ Real.cos (5593/1024) ≤ (6812911911/10000000000)) ∧ ((-228753909/312500000) ≤ Real.sin (5593/1024) ∧ Real.sin (5593/1024) ≤ (-7320125087/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp297 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt299 : ((3993971839/5000000000) ≤ Real.cos (661/1024) ∧ Real.cos (661/1024) ≤ (7987943679/10000000000)) ∧ ((3008020769/5000000000) ≤ Real.sin (661/1024) ∧ Real.sin (661/1024) ≤ (6016041539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp300 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt302 : ((-782261541/2000000000) ≤ Real.cos (505/256) ∧ Real.cos (505/256) ≤ (-488913463/1250000000)) ∧ ((920335113/1000000000) ≤ Real.sin (505/256) ∧ Real.sin (505/256) ≤ (9203351131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp303 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt305 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp306 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt308 : ((-2009362643/5000000000) ≤ Real.cos (2201/512) ∧ Real.cos (2201/512) ≤ (-803745057/2000000000)) ∧ ((-9156956213/10000000000) ≤ Real.sin (2201/512) ∧ Real.sin (2201/512) ≤ (-2289239053/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp309 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt311 : ((2899743457/5000000000) ≤ Real.cos (5459/1024) ∧ Real.cos (5459/1024) ≤ (1159897383/2000000000)) ∧ ((-8146530031/10000000000) ≤ Real.sin (5459/1024) ∧ Real.sin (5459/1024) ≤ (-814653003/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp312 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt314 : ((4999827003/5000000000) ≤ Real.cos (12885/2048) ∧ Real.cos (12885/2048) ≤ (9999654007/10000000000)) ∧ ((83185031/10000000000) ≤ Real.sin (12885/2048) ∧ Real.sin (12885/2048) ≤ (10398129/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp315 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt317 : ((6163176193/10000000000) ≤ Real.cos (1857/2048) ∧ Real.cos (1857/2048) ≤ (3081588097/5000000000)) ∧ ((314999071/400000000) ≤ Real.sin (1857/2048) ∧ Real.sin (1857/2048) ≤ (984372097/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp318 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt320 : ((-1792068943/10000000000) ≤ Real.cos (1793/1024) ∧ Real.cos (1793/1024) ≤ (-896034471/5000000000)) ∧ ((2459528523/2500000000) ≤ Real.sin (1793/1024) ∧ Real.sin (1793/1024) ≤ (9838114093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp321 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt323 : ((-1656613447/2000000000) ≤ Real.cos (163/64) ∧ Real.cos (163/64) ≤ (-4141533617/5000000000)) ∧ ((2801374537/5000000000) ≤ Real.sin (163/64) ∧ Real.sin (163/64) ≤ (224109963/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp324 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt326 : ((-1234388201/1250000000) ≤ Real.cos (3379/1024) ∧ Real.cos (3379/1024) ≤ (-9875105607/10000000000)) ∧ ((-19694103/125000000) ≤ Real.sin (3379/1024) ∧ Real.sin (3379/1024) ≤ (-1575528239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp327 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt329 : ((-257144803/400000000) ≤ Real.cos (8221/2048) ∧ Real.cos (8221/2048) ≤ (-3214310037/5000000000)) ∧ ((-7659820099/10000000000) ≤ Real.sin (8221/2048) ∧ Real.sin (8221/2048) ≤ (-3829910049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp330 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt332 : ((-190284569/10000000000) ≤ Real.cos (2403/512) ∧ Real.cos (2403/512) ≤ (-23785571/1250000000)) ∧ ((-4999094713/5000000000) ≤ Real.sin (2403/512) ∧ Real.sin (2403/512) ≤ (-399927577/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp333 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt335 : ((5882714321/10000000000) ≤ Real.cos (10939/2048) ∧ Real.cos (10939/2048) ≤ (2941357161/5000000000)) ∧ ((-505414713/625000000) ≤ Real.sin (10939/2048) ∧ Real.sin (10939/2048) ≤ (-8086635407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp336 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt338 : ((1896432413/2000000000) ≤ Real.cos (6103/1024) ∧ Real.cos (6103/1024) ≤ (4741081033/5000000000)) ∧ ((-3176256061/10000000000) ≤ Real.sin (6103/1024) ∧ Real.sin (6103/1024) ≤ (-158812803/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp339 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 134 256 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (((22:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3367361/16777216) :=
  rpow_hi 22 (by norm_num) (133/256) 133 256 (3367361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt383 : ((-4866669179/5000000000) ≤ Real.cos (1727/512) ∧ Real.cos (1727/512) ≤ (-9733338357/10000000000)) ∧ ((-458786417/2000000000) ≤ Real.sin (1727/512) ∧ Real.sin (1727/512) ≤ (-573483021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt384 : ((-2299416063/2500000000) ≤ Real.cos (701/256) ∧ Real.cos (701/256) ≤ (-9197664251/10000000000)) ∧ ((3924662063/10000000000) ≤ Real.sin (701/256) ∧ Real.sin (701/256) ≤ (245291379/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt385 : ((8949833969/10000000000) ≤ Real.cos (947/2048) ∧ Real.cos (947/2048) ≤ (894983397/1000000000)) ∧ ((4460994499/10000000000) ≤ Real.sin (947/2048) ∧ Real.sin (947/2048) ≤ (8921989/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt386 : ((-9090922661/10000000000) ≤ Real.cos (3657/1024) ∧ Real.cos (3657/1024) ≤ (-454546133/500000000)) ∧ ((-2082974147/5000000000) ≤ Real.sin (3657/1024) ∧ Real.sin (3657/1024) ≤ (-4165948293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt387 : ((9851852453/10000000000) ≤ Real.cos (12515/2048) ∧ Real.cos (12515/2048) ≤ (4925926227/5000000000)) ∧ ((-1714935347/10000000000) ≤ Real.sin (12515/2048) ∧ Real.sin (12515/2048) ≤ (-857467673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt388 : ((-786753029/2000000000) ≤ Real.cos (4045/2048) ∧ Real.cos (4045/2048) ≤ (-491720643/1250000000)) ∧ ((9193774621/10000000000) ≤ Real.sin (4045/2048) ∧ Real.sin (4045/2048) ≤ (4596887311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt389 : ((-3843927193/5000000000) ≤ Real.cos (7855/2048) ∧ Real.cos (7855/2048) ≤ (-1537570877/2000000000)) ∧ ((-3197534009/5000000000) ≤ Real.sin (7855/2048) ∧ Real.sin (7855/2048) ≤ (-6395068017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt390 : ((6919405537/10000000000) ≤ Real.cos (701/128) ∧ Real.cos (701/128) ≤ (3459702769/5000000000)) ∧ ((-7219544793/10000000000) ≤ Real.sin (701/128) ∧ Real.sin (701/128) ≤ (-902443099/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt391 : ((7892971783/10000000000) ≤ Real.cos (677/1024) ∧ Real.cos (677/1024) ≤ (986621473/1250000000)) ∧ ((3070056857/5000000000) ≤ Real.sin (677/1024) ∧ Real.sin (677/1024) ≤ (1228022743/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt392 : ((-4059089723/10000000000) ≤ Real.cos (4073/2048) ∧ Real.cos (4073/2048) ≤ (-2029544861/5000000000)) ∧ ((9139135113/10000000000) ≤ Real.sin (4073/2048) ∧ Real.sin (4073/2048) ≤ (4569567557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt393 : ((-623909149/625000000) ≤ Real.cos (6555/2048) ∧ Real.cos (6555/2048) ≤ (-9982546383/10000000000)) ∧ ((-590565579/10000000000) ≤ Real.sin (6555/2048) ∧ Real.sin (6555/2048) ≤ (-295282789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt394 : ((-3861655107/10000000000) ≤ Real.cos (8839/2048) ∧ Real.cos (8839/2048) ≤ (-1930827553/5000000000)) ∧ ((-9224295087/10000000000) ≤ Real.sin (8839/2048) ∧ Real.sin (8839/2048) ≤ (-4612147543/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt395 : ((371116011/625000000) ≤ Real.cos (10953/2048) ∧ Real.cos (10953/2048) ≤ (5937856177/10000000000)) ∧ ((-804623291/1000000000) ≤ Real.sin (10953/2048) ∧ Real.sin (10953/2048) ≤ (-8046232909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt396 : ((4998262029/5000000000) ≤ Real.cos (27/1024) ∧ Real.cos (27/1024) ≤ (9996524059/10000000000)) ∧ ((65910331/2500000000) ≤ Real.sin (27/1024) ∧ Real.sin (27/1024) ≤ (10545653/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt397 : ((1504001489/2500000000) ≤ Real.cos (1895/2048) ∧ Real.cos (1895/2048) ≤ (6016005957/10000000000)) ∧ ((1996992619/2500000000) ≤ Real.sin (1895/2048) ∧ Real.sin (1895/2048) ≤ (7987970477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt398 : ((-494769899/2500000000) ≤ Real.cos (3625/2048) ∧ Real.cos (3625/2048) ≤ (-395815919/2000000000)) ∧ ((392088243/400000000) ≤ Real.sin (3625/2048) ∧ Real.sin (3625/2048) ≤ (2450551519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt399 : ((-1048531493/1250000000) ≤ Real.cos (5255/2048) ∧ Real.cos (5255/2048) ≤ (-8388251943/10000000000)) ∧ ((5444008571/10000000000) ≤ Real.sin (5255/2048) ∧ Real.sin (5255/2048) ≤ (1361002143/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt400 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt401 : ((-3138898801/5000000000) ≤ Real.cos (8261/2048) ∧ Real.cos (8261/2048) ≤ (-6277797601/10000000000)) ∧ ((-3891955077/5000000000) ≤ Real.sin (8261/2048) ∧ Real.sin (8261/2048) ≤ (-7783910153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt402 : ((9899257/10000000000) ≤ Real.cos (9653/2048) ∧ Real.cos (9653/2048) ≤ (4949629/5000000000)) ∧ ((-9999995101/10000000000) ≤ Real.sin (9653/2048) ∧ Real.sin (9653/2048) ≤ (-99999951/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt403 : ((1208683071/2000000000) ≤ Real.cos (2745/512) ∧ Real.cos (2745/512) ≤ (1510853839/2500000000)) ∧ ((-3983626829/5000000000) ≤ Real.sin (2745/512) ∧ Real.sin (2745/512) ≤ (-7967253657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt404 : ((9546756173/10000000000) ≤ Real.cos (12249/2048) ∧ Real.cos (12249/2048) ≤ (4773378087/5000000000)) ∧ ((-1488241123/5000000000) ≤ Real.sin (12249/2048) ∧ Real.sin (12249/2048) ≤ (-595296449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt405 : ((9580929471/10000000000) ≤ Real.cos (595/2048) ∧ Real.cos (595/2048) ≤ (149702023/156250000)) ∧ ((716143773/2500000000) ≤ Real.sin (595/2048) ∧ Real.sin (595/2048) ≤ (2864575093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp406 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp407 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp408 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 134 256 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp409 : (((23:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1645243/8388608) :=
  rpow_hi 23 (by norm_num) (133/256) 133 256 (1645243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp410 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 134 256 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp411 : (((24:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3218529/16777216) :=
  rpow_hi 24 (by norm_num) (133/256) 133 256 (3218529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6872175437/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-427826207/625000000) := imul_px (-6872175437/10000000000) (-427826207/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-849785601/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-103805321/625000000) := imul_px (-849785601/5000000000) (-103805321/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3127824563/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (197173793/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-849785601/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-103805321/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-53502129/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1327640269/2500000000) := imul_px (-53502129/100000000) (-1327640269/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2160727699/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (442187031/2000000000) := imul_nn (2160727699/10000000000) (442187031/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2222388337/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-538945097/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (461156497/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (550050019/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4398104843/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2221745823/5000000000) := imul_nn (4398104843/10000000000) (2221745823/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2280174587/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2333697691/10000000000) := imul_nn (2280174587/10000000000) (2333697691/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1087858253/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1143855629/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (685332771/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (288374771/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4036136813/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-997447373/2500000000) := imul_px (-4036136813/10000000000) (-997447373/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1969839163/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-95704357/500000000) := imul_px (-1969839163/10000000000) (-95704357/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1860420307/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-851039117/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (771491921/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (96966057/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (4005774903/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2525761/6250000) := imul_nn (4005774903/10000000000) (2525761/6250000) hp6 hc6 (by norm_num)
  have hi6 : (-627884233/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-575460477/10000000000) := imul_px (-627884233/10000000000) (-575460477/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (536338649/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1169569683/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (17950961/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (394200093/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1598304861/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-154237941/1000000000) := imul_px (-1598304861/10000000000) (-154237941/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (339915249/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3445407567/10000000000) := imul_nn (339915249/1000000000) (3445407567/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (109409947/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (199189989/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1771380089/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (191980383/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2671565603/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2617490511/10000000000) := imul_px (-2671565603/10000000000) (-2617490511/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-470608103/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2297098913/10000000000) := imul_px (-470608103/2000000000) (-2297098913/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-531128967/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-364146111/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1189719663/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1542508747/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (584371171/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1195981631/5000000000) := imul_nn (584371171/2500000000) (1195981631/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2356474351/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-460356167/2000000000) := imul_px (-2356474351/10000000000) (-460356167/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (13310551/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (571232707/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9115271/78125000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-94909011/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (479738171/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2451685903/10000000000) := imul_nn (479738171/2000000000) (2451685903/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (989756327/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (7950047/39062500) := imul_nn (989756327/5000000000) (7950047/39062500) hp10 hs10 (by norm_num)
  have hS10 : (2611659671/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (302291861/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (406378983/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (159492493/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-266295779/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-318799801/2500000000) := imul_px (-266295779/2000000000) (-318799801/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (669998341/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1363315939/5000000000) := imul_nn (669998341/2500000000) (1363315939/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (160022597/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (873859703/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (349275133/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2001285911/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2876802287/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2844541981/10000000000) := imul_px (-2876802287/10000000000) (-2844541981/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-72152149/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-119177033/5000000000) := imul_px (-72152149/2500000000) (-119177033/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1596621511/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-43872903/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1602071367/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (941054439/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1006287843/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-19051457/200000000) := imul_px (-1006287843/10000000000) (-19051457/200000000) hp13 hc13 (by norm_num)
  have hi13 : (-2601353477/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-639689187/2500000000) := imul_px (-2601353477/10000000000) (-639689187/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1301454677/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-81975817/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (602789257/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (75341313/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (6347639/39062500) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (419796023/2500000000) := imul_nn (6347639/39062500) (419796023/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-421786209/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1028979031/5000000000) := imul_px (-421786209/2000000000) (-1028979031/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-97791377/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-370211333/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-376535447/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-426248527/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2548364341/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2578480991/10000000000) := imul_nn (2548364341/10000000000) (2578480991/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (135157909/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (18342013/1000000000) := imul_nn (135157909/10000000000) (18342013/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (1570450571/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1104134829/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1370983879/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-167269231/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (279119363/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (22639053/156250000) := imul_nn (279119363/2000000000) (22639053/156250000) hp16 hc16 (by norm_num)
  have hi16 : (251927639/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (257997909/1250000000) := imul_nn (251927639/1250000000) (257997909/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (1483023693/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (73143381/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (644437233/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (348726587/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-117981951/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-4318383/80000000) := imul_px (-117981951/2000000000) (-4318383/80000000) hp17 hc17 (by norm_num)
  have hi17 : (581658593/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2363248369/10000000000) := imul_nn (581658593/2500000000) (2363248369/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2376137631/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (124694847/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (594214321/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3758154717/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2036233357/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1990184129/10000000000) := imul_px (-2036233357/10000000000) (-1990184129/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (46959089/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (613270139/5000000000) := imul_nn (46959089/400000000) (613270139/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (169952137/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (563593523/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (414504883/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (996938999/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-140346687/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-552539617/2500000000) := imul_px (-140346687/625000000) (-552539617/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-514496631/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-23245579/500000000) := imul_px (-514496631/10000000000) (-23245579/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-952821359/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-541485711/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3630552199/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (903956683/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-337914217/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-650322801/5000000000) := imul_px (-337914217/2500000000) (-650322801/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-361584507/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-17606239/100000000) := imul_px (-361584507/2000000000) (-17606239/100000000) hp20 hs20 (by norm_num)
  have hS20 : (-1628649793/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2327751/9765625) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (56957177/312500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (551831903/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (4148663/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (111837543/10000000000) := imul_nn (4148663/625000000) (111837543/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2181260519/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-538386407/2500000000) := imul_px (-2181260519/10000000000) (-538386407/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-1595460489/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2271779481/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-71726171/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (605613887/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (176501615129159355673/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (22073134159438140033/512000000000000000) := imul_nn (176501615129159355673/4096000000000000000) (22073134159438140033/512000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5654025/1048576) (5675511/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (1383/256) (10743/1048576) (by norm_num) hx22
  have hc22r : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (402752661/625000000) := cos_encl2 _ (1383/256) (isub (6285669323/10000000000) (402752661/625000000) (imul_nn (159117223/250000000) (6365022979/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-79019597/10000000000) (79019597/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7647131541/10000000000) := sin_encl2 _ (1383/256) (iadd (-7777959769/10000000000) (-7647131541/10000000000) (imul_py (-7712748051/10000000000) (-7712343259/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-32605859/5000000000) (32605859/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (402752661/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7647131541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (331006177/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (686937733/5000000000) := imul_nn (331006177/2500000000) (686937733/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-207283471/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1610805563/10000000000) := imul_px (-207283471/1250000000) (-1610805563/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-186689627/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-179580803/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2016898623/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-251297919/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89519927611858245403/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (22390564195956465627/512000000000000000) := imul_nn (89519927611858245403/2048000000000000000) (22390564195956465627/512000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1575873/262144) (1581375/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12333/2048) (2751/262144) (by norm_num) hx23
  have hc23r : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9687876779/10000000000) := cos_encl2 _ (12333/2048) (isub (2408285407/2500000000) (9687876779/10000000000) (imul_nn (483012161/500000000) (9660775187/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-3387699/1250000000) (3387699/1250000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1240498969/5000000000) := sin_encl2 _ (12333/2048) (iadd (-2683904981/10000000000) (-1240498969/5000000000) (imul_py (-2582522563/10000000000) (-645595089/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-50691209/5000000000) (50691209/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9687876779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1240498969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (248024437/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2020063473/10000000000) := imul_nn (248024437/1250000000) (2020063473/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-559633297/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-255512953/5000000000) := imul_px (-559633297/10000000000) (-255512953/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (58649613/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (561079729/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-32206649/125000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-758108791/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (181470051766644104101/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22694482402521087863/512000000000000000) := imul_nn (181470051766644104101/4096000000000000000) (22694482402521087863/512000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (168773/524288) (179899/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (681/2048) (5563/524288) (by norm_num) hx24
  have hc24r : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9486864701/10000000000) := cos_encl2 _ (681/2048) (isub (1883412263/2000000000) (9486864701/10000000000) (imul_nn (2362924241/2500000000) (2363057263/2500000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-34635649/10000000000) (34635649/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (841137361/2500000000) := sin_encl2 _ (681/2048) (iadd (197736151/625000000) (841137361/2500000000) (imul_nn (3264072053/10000000000) (3264255807/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-100293637/10000000000) (100293637/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9486864701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (841137361/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (949266233/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (38729987/200000000) := imul_nn (949266233/5000000000) (38729987/200000000) hp24 hc24 (by norm_num)
  have hi24 : (318917751/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (343393103/5000000000) := imul_nn (318917751/5000000000) (343393103/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (503957923/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (382332351/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-969348209/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-51839461/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (22975128559468148107/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22985992265390235959/512000000000000000) := imul_nn (22975128559468148107/512000000000000000) (22985992265390235959/512000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (233569/262144) (239263/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1847/2048) (2847/262144) (by norm_num) hx25
  have hc25r : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143376247/5000000000) := cos_encl2 _ (1847/2048) (isub (305799549/500000000) (3143376247/5000000000) (imul_nn (6201188869/10000000000) (1240310921/2000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-85197889/10000000000) (85197889/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7912141017/10000000000) := sin_encl2 _ (1847/2048) (iadd (1944243777/2500000000) (7912141017/10000000000) (imul_nn (392216337/500000000) (1568957877/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-4209477/625000000) (4209477/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (3143376247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (7912141017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1207913263/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1257351549/10000000000) := imul_nn (1207913263/10000000000) (1257351549/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1535958999/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (395607381/2500000000) := imul_nn (1535958999/10000000000) (395607381/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (644748991/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4316010357/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-402737419/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (188249537/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186040570417510683237/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (23266067378017822721/512000000000000000) := imul_nn (186040570417510683237/4096000000000000000) (23266067378017822721/512000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1507599/1048576) (1530609/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2967/2048) (11505/1048576) (by norm_num) hx26
  have hc26r : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (663266673/5000000000) := cos_encl2 _ (2967/2048) (isub (554326201/5000000000) (663266673/5000000000) (imul_nn (1217556227/10000000000) (1217629521/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-4356153/400000000) (4356153/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9938951951/10000000000) := sin_encl2 _ (2967/2048) (iadd (4955817391/5000000000) (9938951951/10000000000) (imul_nn (4962497321/5000000000) (9925592091/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-667993/500000000) (667993/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (663266673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9938951951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (107337409/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (260154771/10000000000) := imul_nn (107337409/5000000000) (260154771/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1919247541/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1949190171/10000000000) := imul_nn (1919247541/10000000000) (1949190171/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3438419773/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (572020641/1250000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (758255061/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2702188319/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (23524447610707403723/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23535571060143340289/512000000000000000) := imul_nn (23524447610707403723/512000000000000000) (23535571060143340289/512000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1029489/524288) (1041039/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (1011/512) (5775/524288) (by norm_num) hx27
  have hc27r : (-806113107/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1913873577/5000000000) := cos_encl2 _ (1011/512) (isub (-806113107/2000000000) (-1913873577/5000000000) (imul_py (-3929275529/10000000000) (-98225929/250000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-50645003/5000000000) (50645003/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (571990983/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238975037/10000000000) := sin_encl2 _ (1011/512) (iadd (571990983/625000000) (9238975037/10000000000) (imul_nn (1149392057/1250000000) (9195694309/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-5410091/1250000000) (5410091/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-806113107/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1913873577/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (571990983/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (9238975037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-387841623/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-727226547/10000000000) := imul_px (-387841623/5000000000) (-727226547/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1738744013/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (444510707/2500000000) := imul_nn (1738744013/10000000000) (444510707/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (2662736527/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3848938581/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (651050827/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4480231147/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (95136104867730153029/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2974409050895944833/64000000000000000) := imul_nn (95136104867730153029/2048000000000000000) (2974409050895944833/64000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2590899/1048576) (2614093/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5083/2048) (11597/1048576) (by norm_num) hx28
  have hc28r : (-1593958337/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7833749469/10000000000) := cos_encl2 _ (5083/2048) (isub (-1593958337/2000000000) (-7833749469/10000000000) (imul_py (-3951006109/5000000000) (-987691117/1250000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-67779467/10000000000) (67779467/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (3020352791/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (621586913/1000000000) := sin_encl2 _ (5083/2048) (iadd (3020352791/5000000000) (621586913/1000000000) (imul_nn (6128099949/10000000000) (6128474763/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-87394367/10000000000) (87394367/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1593958337/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7833749469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (3020352791/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (621586913/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-753075051/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-146129321/1000000000) := imul_px (-753075051/5000000000) (-146129321/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (1126822103/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (234937933/2000000000) := imul_nn (1126822103/10000000000) (234937933/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (46263457/400000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (2387645371/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2191038119/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1413730203/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (24034494898500454291/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (192366876175518759/4096000000000000) := imul_nn (24034494898500454291/512000000000000000) (192366876175518759/4096000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3103859/1048576) (3127181/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6085/2048) (11661/1048576) (by norm_num) hx29
  have hc29r : (-9874026439/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9835700229/10000000000) := cos_encl2 _ (6085/2048) (isub (-9874026439/10000000000) (-9835700229/10000000000) (imul_py (-9855168037/10000000000) (-9854558631/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-9429201/5000000000) (9429201/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (158607581/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (225671913/1250000000) := sin_encl2 _ (6085/2048) (iadd (158607581/1000000000) (225671913/1250000000) (imul_nn (847836563/5000000000) (423944497/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27399329/2500000000) (27399329/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9874026439/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9835700229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (158607581/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (225671913/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-73342479/400000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-901287831/5000000000) := imul_px (-73342479/400000000) (-901287831/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (145338999/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (67050003/2000000000) := imul_nn (145338999/5000000000) (67050003/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-13539511/200000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (585069709/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1168188559/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5990170827/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-58506971/2000000000) (13539511/400000000) hM hS29 (by norm_num)
  have e2 := imul_nn (65141342683/10000000000) (5221656479/625000000) hT hI29 (by norm_num)
  have e3 := icmul (-2126931891/400000000) (-26137347099/5000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (11675510553/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (31610297241/10000000000) := iadd (11675510553/10000000000) (31610297241/10000000000) (iadd (16212201957/2500000000) (83884991439/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4720978909/5000000000) (8160122641/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-1497542707/5000000000) (-2318124171/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (4214830971/5000000000) (1944450087/2000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-8423042041/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (2725546113/10000000000) := isub (-8423042041/5000000000) (2725546113/10000000000) (isub (-7123833647/10000000000) (2231041611/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (894246519/10000000000) (229195247/2500000000) hM hr29 (by norm_num)
  have u2 := imul_nn (4052247159/10000000000) (467582101/1000000000) hT hi29 (by norm_num)
  have hY := iadd (2473246839/5000000000) (2796300999/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12786587953/5000000000) (-12564559677/5000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-10476563/625000000) (-72101769/5000000000) hM hi29 (by norm_num)
  have hYI := isub (-1589310773/625000000) (-12480747173/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-973890857697/5000000000) (-1945904336571/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1089630127/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (43845497471/1250000000) (71427569779/2000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (0) (9132463/2500000000) hwi hi29 (by norm_num)
  have hZ := iadd (43845497471/1250000000) (357174378747/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-199790437/10000000000) (0) hwi hr29 (by norm_num)
  have g4 := imul_py (-65299384931/10000000000) (-11312631537/2000000000) hw hi29 (by norm_num)
  have hZI := isub (3522710453/625000000) (65299384931/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1235894003/1250000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (754085339/250000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-4203373211/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (488364819/312500000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1235894003/1250000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (1/2) (129/256) (7141/512) (3115453/16777216) (1235894003/1250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6853593263/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6826710171/10000000000) := imul_px (-6853593263/10000000000) (-6826710171/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-211871951/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1656394183/10000000000) := imul_px (-211871951/1250000000) (-1656394183/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3146406737/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3173289829/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-211871951/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1656394183/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp86 rp87 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1331825391/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1321955071/2500000000) := imul_px (-1331825391/2500000000) (-1321955071/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (537868767/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1100733609/5000000000) := imul_nn (537868767/2500000000) (1100733609/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2180894827/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-422906091/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (22824973/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (109014607/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4374352879/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1104873601/2500000000) := imul_nn (4374352879/10000000000) (1104873601/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (453572101/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (232109447/1000000000) := imul_nn (453572101/2000000000) (232109447/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (548364513/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2304963949/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (544871993/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (573233501/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1002710359/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3964785261/10000000000) := imul_px (-1002710359/2500000000) (-3964785261/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-978746869/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-38041829/200000000) := imul_px (-978746869/5000000000) (-38041829/200000000) hp5 hs5 (by norm_num)
  have hS5 : (-227172923/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-6483677/39062500) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (766866227/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (192815211/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp92 rp93 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3977836057/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1003257921/2500000000) := imul_nn (3977836057/10000000000) (1003257921/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-124700997/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-285723423/5000000000) := imul_px (-124700997/2000000000) (-285723423/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2160452673/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (588302593/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (71680621/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (392629209/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-99137617/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-382674999/2500000000) := imul_px (-99137617/625000000) (-382674999/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (421676621/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1709658797/5000000000) := imul_nn (421676621/1250000000) (1709658797/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (574250801/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (102813797/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (351677421/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3811946803/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-41405517/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2596314903/10000000000) := imul_px (-41405517/156250000) (-2596314903/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1167002407/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1139257643/5000000000) := imul_px (-1167002407/5000000000) (-1139257643/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2075702287/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1773804527/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (295692349/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1533431517/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp98 rp99 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (463501643/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (592880249/2500000000) := imul_nn (463501643/2000000000) (592880249/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2336335381/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-285263687/1250000000) := imul_px (-2336335381/10000000000) (-285263687/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (30225741/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (597716469/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-230713197/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-748677979/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (237721223/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (12148667/50000000) := imul_nn (237721223/1000000000) (12148667/50000000) hp10 hc10 (by norm_num)
  have hi10 : (1961787481/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1008494327/5000000000) := imul_nn (1961787481/10000000000) (1008494327/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1309509079/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3027449869/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (101027687/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (50732427/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp102 rp103 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-659532839/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-7895689/62500000) := imul_px (-659532839/5000000000) (-7895689/62500000) hp11 hc11 (by norm_num)
  have hi11 : (2655007193/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1350605909/5000000000) := imul_nn (2655007193/10000000000) (1350605909/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (8124703/62500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1764139629/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3463228689/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3969522493/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp104 rp105 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2849012973/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2817064311/10000000000) := imul_px (-2849012973/10000000000) (-2817064311/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-285820697/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-236051617/10000000000) := imul_px (-285820697/10000000000) (-236051617/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1549060493/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-526462341/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (397175999/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (933367719/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp106 rp107 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-996255813/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-117884553/1250000000) := imul_px (-996255813/10000000000) (-117884553/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2575419691/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2533247891/10000000000) := imul_px (-2575419691/10000000000) (-2533247891/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1272658153/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-998000553/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (601988301/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (240044597/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp108 rp109 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (402082427/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (415490679/2500000000) := imul_nn (402082427/2500000000) (415490679/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2087302271/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-63651617/312500000) := imul_px (-2087302271/10000000000) (-63651617/312500000) hp14 hs14 (by norm_num)
  have hS14 : (-468493299/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-33403839/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-148531397/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-836628759/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp110 rp111 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (630387193/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2551348929/10000000000) := imul_nn (630387193/2500000000) (2551348929/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (16716961/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (45372523/2500000000) := imul_nn (16716961/1250000000) (45372523/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (792281087/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2217310539/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-675789141/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-655138667/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp112 rp113 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (690281611/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (286658443/2000000000) := imul_nn (690281611/5000000000) (286658443/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1993710671/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (255218821/1250000000) := imul_nn (1993710671/10000000000) (255218821/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (741281349/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1825301377/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (642132389/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1386611901/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp114 rp115 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-291708549/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-133464191/2500000000) := imul_px (-291708549/5000000000) (-133464191/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1150513509/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2282459/9765625) := imul_nn (1150513509/5000000000) (2282459/9765625) hp17 hs17 (by norm_num)
  have hS17 : (1190854149/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (311674599/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2943159407/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3723849917/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp116 rp117 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-503343191/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1967840279/10000000000) := imul_px (-503343191/2500000000) (-1967840279/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1160796951/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (121277003/1000000000) := imul_nn (1160796951/10000000000) (121277003/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (184167767/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1148905711/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2051978179/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4936619947/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp118 rp119 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2219867329/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-109244163/500000000) := imul_px (-2219867329/10000000000) (-109244163/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-508612941/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-229797443/5000000000) := imul_px (-508612941/10000000000) (-229797443/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-370306359/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1035977549/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3595343417/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4477025061/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp120 rp121 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1335932043/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-321378487/2500000000) := imul_px (-1335932043/10000000000) (-321378487/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-893444817/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-870070439/5000000000) := imul_px (-893444817/5000000000) (-870070439/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1593731919/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2321491497/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1808453783/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2736884183/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp122 rp123 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (128113/19531250) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (55257691/5000000000) := imul_nn (128113/19531250) (55257691/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-215547331/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-3404937/16000000) := imul_px (-215547331/1000000000) (-3404937/16000000) hp21 hs21 (by norm_num)
  have hS21 : (-1560934991/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-442195223/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-347019527/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (304399279/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp124 rp125 h1 h2
  have hx22r : (176501615129159355673/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (22073134159438140033/512000000000000000) := imul_nn (176501615129159355673/4096000000000000000) (22073134159438140033/512000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5654025/1048576) (5675511/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (1383/256) (10743/1048576) (by norm_num) hx22
  have hc22r : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (402752661/625000000) := cos_encl2 _ (1383/256) (isub (6285669323/10000000000) (402752661/625000000) (imul_nn (159117223/250000000) (6365022979/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-79019597/10000000000) (79019597/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7647131541/10000000000) := sin_encl2 _ (1383/256) (iadd (-7777959769/10000000000) (-7647131541/10000000000) (imul_py (-7712748051/10000000000) (-7712343259/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-32605859/5000000000) (32605859/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (402752661/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7647131541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (163516761/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1357386657/10000000000) := imul_nn (163516761/1250000000) (1357386657/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-65534631/400000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-397868267/2500000000) := imul_px (-65534631/400000000) (-397868267/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-906867947/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-426794729/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-992692651/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-98267451/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp126 rp127 h1 h2
  have hx23r : (89519927611858245403/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (22390564195956465627/512000000000000000) := imul_nn (89519927611858245403/2048000000000000000) (22390564195956465627/512000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1575873/262144) (1581375/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12333/2048) (2751/262144) (by norm_num) hx23
  have hc23r : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9687876779/10000000000) := cos_encl2 _ (12333/2048) (isub (2408285407/2500000000) (9687876779/10000000000) (imul_nn (483012161/500000000) (9660775187/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-3387699/1250000000) (3387699/1250000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1240498969/5000000000) := sin_encl2 _ (12333/2048) (iadd (-2683904981/10000000000) (-1240498969/5000000000) (imul_py (-2582522563/10000000000) (-645595089/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-50691209/5000000000) (50691209/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9687876779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1240498969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (980020733/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (498868127/2500000000) := imul_nn (980020733/5000000000) (498868127/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-276410339/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-12620127/250000000) := imul_px (-276410339/5000000000) (-12620127/250000000) hp23 hs23 (by norm_num)
  have hS23 : (36576393/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (22837661/200000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-126910299/500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-148747959/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp128 rp129 h1 h2
  have hx24r : (181470051766644104101/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22694482402521087863/512000000000000000) := imul_nn (181470051766644104101/4096000000000000000) (22694482402521087863/512000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (168773/524288) (179899/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (681/2048) (5563/524288) (by norm_num) hx24
  have hc24r : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9486864701/10000000000) := cos_encl2 _ (681/2048) (isub (1883412263/2000000000) (9486864701/10000000000) (imul_nn (2362924241/2500000000) (2363057263/2500000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-34635649/10000000000) (34635649/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (841137361/2500000000) := sin_encl2 _ (681/2048) (iadd (197736151/625000000) (841137361/2500000000) (imul_nn (3264072053/10000000000) (3264255807/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-100293637/10000000000) (100293637/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9486864701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (841137361/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (117194337/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1912608049/10000000000) := imul_nn (117194337/625000000) (1912608049/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (62996623/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (678313073/10000000000) := imul_nn (62996623/1000000000) (678313073/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (505353741/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3054491099/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-7632959/40000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-809166517/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp130 rp131 h1 h2
  have hx25r : (22975128559468148107/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22985992265390235959/512000000000000000) := imul_nn (22975128559468148107/512000000000000000) (22985992265390235959/512000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (233569/262144) (239263/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1847/2048) (2847/262144) (by norm_num) hx25
  have hc25r : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143376247/5000000000) := cos_encl2 _ (1847/2048) (isub (305799549/500000000) (3143376247/5000000000) (imul_nn (6201188869/10000000000) (1240310921/2000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-85197889/10000000000) (85197889/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7912141017/10000000000) := sin_encl2 _ (1847/2048) (iadd (1944243777/2500000000) (7912141017/10000000000) (imul_nn (392216337/500000000) (1568957877/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-4209477/625000000) (4209477/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (3143376247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (7912141017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1192820517/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (620820339/5000000000) := imul_nn (1192820517/10000000000) (620820339/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1516767357/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (48833023/312500000) := imul_nn (1516767357/10000000000) (48833023/312500000) hp25 hs25 (by norm_num)
  have hS25 : (3214235481/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4296131777/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-391472393/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (753490219/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp132 rp133 h1 h2
  have hx26r : (186040570417510683237/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (23266067378017822721/512000000000000000) := imul_nn (186040570417510683237/4096000000000000000) (23266067378017822721/512000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1507599/1048576) (1530609/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2967/2048) (11505/1048576) (by norm_num) hx26
  have hc26r : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (663266673/5000000000) := cos_encl2 _ (2967/2048) (isub (554326201/5000000000) (663266673/5000000000) (imul_nn (1217556227/10000000000) (1217629521/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-4356153/400000000) (4356153/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9938951951/10000000000) := sin_encl2 _ (2967/2048) (iadd (4955817391/5000000000) (9938951951/10000000000) (imul_nn (4962497321/5000000000) (9925592091/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-667993/500000000) (667993/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (663266673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9938951951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (211960019/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (25686477/1000000000) := imul_nn (211960019/10000000000) (25686477/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (473744137/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1924540087/10000000000) := imul_nn (473744137/2500000000) (1924540087/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (6852391/20000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4552996547/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (300700831/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1339015153/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp134 rp135 h1 h2
  have hx27r : (23524447610707403723/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23535571060143340289/512000000000000000) := imul_nn (23524447610707403723/512000000000000000) (23535571060143340289/512000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1029489/524288) (1041039/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (1011/512) (5775/524288) (by norm_num) hx27
  have hc27r : (-806113107/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1913873577/5000000000) := cos_encl2 _ (1011/512) (isub (-806113107/2000000000) (-1913873577/5000000000) (imul_py (-3929275529/10000000000) (-98225929/250000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-50645003/5000000000) (50645003/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (571990983/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238975037/10000000000) := sin_encl2 _ (1011/512) (iadd (571990983/625000000) (9238975037/10000000000) (imul_nn (1149392057/1250000000) (9195694309/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-5410091/1250000000) (5410091/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-806113107/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1913873577/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (571990983/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (9238975037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-191440209/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-358962063/5000000000) := imul_px (-191440209/2500000000) (-358962063/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (858251311/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (877649201/5000000000) := imul_nn (858251311/5000000000) (877649201/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (332554333/1250000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3835072421/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3220006777/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1108332177/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp136 rp137 h1 h2
  have hx28r : (95136104867730153029/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2974409050895944833/64000000000000000) := imul_nn (95136104867730153029/2048000000000000000) (2974409050895944833/64000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2590899/1048576) (2614093/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5083/2048) (11597/1048576) (by norm_num) hx28
  have hc28r : (-1593958337/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7833749469/10000000000) := cos_encl2 _ (5083/2048) (isub (-1593958337/2000000000) (-7833749469/10000000000) (imul_py (-3951006109/5000000000) (-987691117/1250000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-67779467/10000000000) (67779467/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (3020352791/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (621586913/1000000000) := sin_encl2 _ (5083/2048) (iadd (3020352791/5000000000) (621586913/1000000000) (imul_nn (6128099949/10000000000) (6128474763/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-87394367/10000000000) (87394367/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1593958337/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7833749469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (3020352791/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (621586913/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1486672651/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-721197853/5000000000) := imul_px (-1486672651/10000000000) (-721197853/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (1112249993/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (579749321/5000000000) := imul_nn (1112249993/10000000000) (579749321/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (1173762013/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (478535343/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (433225677/1000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (111856547/200000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp138 rp139 h1 h2
  have hx29r : (24034494898500454291/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (192366876175518759/4096000000000000) := imul_nn (24034494898500454291/512000000000000000) (192366876175518759/4096000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3103859/1048576) (3127181/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6085/2048) (11661/1048576) (by norm_num) hx29
  have hc29r : (-9874026439/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9835700229/10000000000) := cos_encl2 _ (6085/2048) (isub (-9874026439/10000000000) (-9835700229/10000000000) (imul_py (-9855168037/10000000000) (-9854558631/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-9429201/5000000000) (9429201/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (158607581/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (225671913/1250000000) := sin_encl2 _ (6085/2048) (iadd (158607581/1000000000) (225671913/1250000000) (imul_nn (847836563/5000000000) (423944497/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27399329/2500000000) (27399329/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9874026439/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9835700229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (158607581/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (225671913/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1809602599/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-889510293/5000000000) := imul_px (-1809602599/10000000000) (-889510293/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (35859947/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (330869263/10000000000) := imul_nn (35859947/1250000000) (330869263/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-317920293/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (613656129/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2309568173/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5923696613/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-304430971/10000000000) (315436541/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (64393873167/10000000000) (2581855317/312500000) hT hI29 (by norm_num)
  have e3 := icmul (-52478475371/10000000000) (-25795798497/5000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (464438673/400000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (31343209691/10000000000) := iadd (464438673/400000000) (31343209691/10000000000) (iadd (16022360549/2500000000) (16586961337/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8868237549/10000000000) (4279412517/5000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2938708867/10000000000) (-227348117/1000000000) hM hI29 (by norm_num)
  have f3 := icmul (1039938463/1250000000) (9595208627/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-8094982503/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (3178026197/10000000000) := isub (-8094982503/5000000000) (3178026197/10000000000) (isub (-6594756379/10000000000) (11497533901/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (437805847/5000000000) (44886627/500000000) hM hr29 (by norm_num)
  have u2 := imul_nn (999823649/2500000000) (4614721499/10000000000) hT hi29 (by norm_num)
  have hY := iadd (487490629/1000000000) (5512454039/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6309752031/2500000000) (-12400372861/5000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-82071087/5000000000) (-141198541/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-25097809583/10000000000) (-6159150887/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947781410219/10000000000) (-389180806279/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (544557571/5000000000) (1089630127/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (346180333023/10000000000) (176235515111/5000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (31244489/10000000000) (1126641/156250000) hwi hi29 (by norm_num)
  have hZ := iadd (43276447189/1250000000) (176271567623/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-197179751/5000000000) (-7750233/400000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-64446099969/10000000000) (-27912006173/5000000000) hw hi29 (by norm_num)
  have hZI := isub (13857413211/2500000000) (4015771509/625000000) g3 g4 (by norm_num)
  have hPR2 : (9849600659/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (29918811533/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-3712382621/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (7955782081/5000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9849600659/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (129/256) (65/128) (7141/512) (3074743/16777216) (9849600659/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6841987763/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6815882857/10000000000) := imul_px (-6841987763/10000000000) (-6815882857/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1659182539/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1623134897/10000000000) := imul_px (-1659182539/10000000000) (-1623134897/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3158012237/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3184117143/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1659182539/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1623134897/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt143.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1057929877/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5250141593/10000000000) := imul_px (-1057929877/2000000000) (-5250141593/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2178337217/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2228115987/10000000000) := imul_nn (2178337217/10000000000) (2228115987/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-532909287/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-41320489/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (259577339/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (60498109/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4371822979/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4416496729/10000000000) := imul_nn (4371822979/10000000000) (4416496729/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1107459663/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2267915623/10000000000) := imul_nn (1107459663/5000000000) (2267915623/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2240185831/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2350472279/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (683518501/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2872896713/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2002620097/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-791861757/2000000000) := imul_px (-2002620097/5000000000) (-791861757/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-238122477/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-924475579/5000000000) := imul_px (-238122477/1250000000) (-924475579/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1765054363/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-804418253/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (207273547/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (204789111/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (985638887/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3978130767/10000000000) := imul_nn (985638887/2500000000) (3978130767/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-666092673/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-122686533/2000000000) := imul_px (-666092673/10000000000) (-122686533/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (435500237/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2369294261/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (32600303/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (41051289/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1531685317/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1475788359/10000000000) := imul_px (-1531685317/10000000000) (-1475788359/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3367230639/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3412783199/10000000000) := imul_nn (3367230639/10000000000) (3412783199/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (161453967/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (446752951/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1765116077/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3823296089/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1329670419/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2606544349/10000000000) := imul_px (-1329670419/5000000000) (-2606544349/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-569829173/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1112160111/5000000000) := imul_px (-569829173/2500000000) (-1112160111/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-201352497/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1713038447/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (625457731/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1598975867/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (22637969/100000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2317592357/10000000000) := imul_nn (22637969/100000000) (2317592357/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-235008759/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1148244751/5000000000) := imul_px (-235008759/1000000000) (-1148244751/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (25027193/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (60455391/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-34349129/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-139502727/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp165 rp166 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1192779643/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2437477369/10000000000) := imul_nn (1192779643/5000000000) (2437477369/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (95388873/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (981408819/5000000000) := imul_nn (95388873/500000000) (981408819/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (164739451/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3042031279/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (202151333/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1265304003/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt167.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt167.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt167.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt167.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-632318719/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-605221759/5000000000) := imul_px (-632318719/5000000000) (-605221759/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (530077419/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2695215019/10000000000) := imul_nn (530077419/2000000000) (2695215019/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (685596889/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1831587761/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3458992427/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1980259511/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp171 rp172 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt170.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt170.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt170.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt170.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-706231691/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-27940097/100000000) := imul_px (-706231691/2500000000) (-27940097/100000000) hp12 hc12 (by norm_num)
  have hi12 : (-9503847/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-188754993/10000000000) := imul_px (-9503847/400000000) (-188754993/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-726866493/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-962421939/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (805349063/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3771764029/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp174 rp175 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1029932077/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-976217923/10000000000) := imul_px (-1029932077/10000000000) (-976217923/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-633359791/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2490754283/10000000000) := imul_px (-633359791/2500000000) (-2490754283/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2483665063/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-969319931/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (21498659/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (640504873/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt176.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt176.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt176.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt176.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (389211867/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (804840973/5000000000) := imul_nn (389211867/2500000000) (804840973/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1046468293/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2043631029/10000000000) := imul_px (-1046468293/5000000000) (-2043631029/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-185363519/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-82239479/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-702489749/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-762621283/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt179.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt179.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt179.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt179.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1248915001/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (631624093/2500000000) := imul_nn (1248915001/5000000000) (631624093/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (87401799/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (133774667/10000000000) := imul_nn (87401799/10000000000) (133774667/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1571012407/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (274692307/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1317577699/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-78605827/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp183 rp184 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt182.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (701245659/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1454634719/10000000000) := imul_nn (701245659/5000000000) (1454634719/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (972924189/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (996908959/5000000000) := imul_nn (972924189/5000000000) (996908959/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (118940149/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (146086927/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (628270679/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (682485651/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt185.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt185.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt185.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt185.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-133617943/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-97041997/2000000000) := imul_px (-133617943/2500000000) (-97041997/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1142917547/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1160540587/5000000000) := imul_nn (1142917547/5000000000) (1160540587/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2439031953/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (316696319/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2914105773/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (921513119/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp189 rp190 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt188.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt188.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt188.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt188.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-984145639/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-384565917/2000000000) := imul_px (-984145639/5000000000) (-384565917/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (592527813/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (247278247/2000000000) := imul_nn (592527813/5000000000) (247278247/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (18829627/400000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (248826721/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4099161399/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4922443711/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt191.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt191.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt191.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt191.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2202866229/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-271117219/1250000000) := imul_px (-2202866229/10000000000) (-271117219/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-57656781/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-206397999/5000000000) := imul_px (-57656781/1250000000) (-206397999/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-866062777/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-924804147/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3637907151/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4509647713/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp195 rp196 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171059308552257602587/4096000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (171059308552257602587/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (532645/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4151/1024) (1317/131072) (by norm_num) hx20
  have hc20r : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-604095173/1000000000) := cos_encl2 _ (4151/1024) (isub (-6200178907/10000000000) (-604095173/1000000000) (imul_py (-6120719807/10000000000) (-612041083/1000000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-794591/100000000) (794591/100000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7846120893/10000000000) := sin_encl2 _ (4151/1024) (iadd (-796952101/1000000000) (-7846120893/10000000000) (imul_py (-988502569/1250000000) (-7907621351/10000000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-30750229/5000000000) (30750229/5000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-604095173/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7846120893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1354332319/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1304198293/10000000000) := imul_px (-1354332319/10000000000) (-1304198293/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-108801093/625000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1693921411/10000000000) := imul_px (-108801093/625000000) (-1693921411/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3086457873/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-55725061/250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1897089663/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1407863151/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp198 rp199 h1 h2
  have hx21r : (86881536805286440297/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1086532973228102477/25600000000000000) := imul_nn (86881536805286440297/2048000000000000000) (1086532973228102477/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4952641/1048576) (4974015/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4847/1024) (10687/1048576) (by norm_num) hx21
  have hc21r : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155987899/5000000000) := cos_encl2 _ (4847/1024) (isub (108171521/10000000000) (155987899/5000000000) (imul_nn (210068203/10000000000) (52519779/2500000000) pt197.1 hd21.1 (by norm_num)) (imul_nx (-50948341/5000000000) (50948341/5000000000) pt197.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997566361/5000000000) := sin_encl2 _ (4847/1024) (iadd (-1999986841/2000000000) (-4997566361/5000000000) (imul_py (-1999558619/2000000000) (-1249659229/1250000000) pt197.2 hd21.1 (by norm_num)) (imul_px (-214111/1000000000) (214111/1000000000) pt197.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (155987899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4997566361/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (1423601/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (66478571/10000000000) := imul_nn (1423601/625000000) (66478571/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2130874681/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2104669513/10000000000) := imul_px (-2130874681/10000000000) (-2104669513/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3063680257/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2162523869/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-116892509/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (711056789/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp201 rp202 h1 h2
  have hx22r : (88209078491459353301/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176501615129264421513/4096000000000000000) := imul_nn (88209078491459353301/2048000000000000000) (176501615129264421513/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2816245/524288) (2827019/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5511/1024) (5387/524288) (by norm_num) hx22
  have hc22r : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143048059/5000000000) := cos_encl2 _ (5511/1024) (isub (3062312207/5000000000) (3143048059/5000000000) (imul_nn (6205196481/10000000000) (6205524051/10000000000) pt200.1 hd22.1 (by norm_num)) (imul_nx (-80572067/10000000000) (80572067/10000000000) pt200.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-243046087/312500000) := sin_encl2 _ (5511/1024) (iadd (-3952705419/5000000000) (-243046087/312500000) (imul_py (-7841649779/10000000000) (-7841235843/10000000000) pt200.2 hd22.1 (by norm_num)) (imul_px (-63761059/10000000000) (63761059/10000000000) pt200.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3143048059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-243046087/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (157415049/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (81764049/625000000) := imul_nn (157415049/1250000000) (81764049/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-1645226893/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-159917277/1000000000) := imul_px (-1645226893/10000000000) (-159917277/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-360871973/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-170859817/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1879011911/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-888115981/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp204 rp205 h1 h2
  have hx23r : (44738799219971607311/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179039855223821613747/4096000000000000000) := imul_nn (44738799219971607311/1024000000000000000) (179039855223821613747/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3141071/524288) (3151921/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12291/2048) (5425/524288) (by norm_num) hx23
  have hc23r : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9634552143/10000000000) := cos_encl2 _ (12291/2048) (isub (9576504747/10000000000) (9634552143/10000000000) (imul_nn (4802635663/5000000000) (2401446391/2500000000) pt203.1 hd23.1 (by norm_num)) (imul_nx (-28766579/10000000000) (28766579/10000000000) pt203.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2680543581/10000000000) := sin_encl2 _ (12291/2048) (iadd (-1439740789/5000000000) (-2680543581/10000000000) (imul_py (-556017399/2000000000) (-694984541/2500000000) pt203.2 hd23.1 (by norm_num)) (imul_px (-99394583/10000000000) (99394583/10000000000) pt203.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9634552143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2680543581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (240599663/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (980165667/5000000000) := imul_nn (240599663/1250000000) (980165667/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-18308901/312500000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-21550673/400000000) := imul_px (-18308901/312500000) (-21550673/400000000) hp23 hs23 (by norm_num)
  have hS23 : (120437439/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1106032249/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2464896743/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-713441403/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp207 rp208 h1 h2
  have hx24r : (90692122156612367537/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181470051766749284143/4096000000000000000) := imul_nn (90692122156612367537/2048000000000000000) (181470051766749284143/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (78895/262144) (84433/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (319/1024) (2769/262144) (by norm_num) hx24
  have hc24r : (1185721251/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1193881689/1250000000) := cos_encl2 _ (319/1024) (isub (1185721251/1250000000) (1193881689/1250000000) (imul_nn (1189768281/1250000000) (1189834659/1250000000) pt206.1 hd24.1 (by norm_num)) (imul_px (-404703/125000000) (404703/125000000) pt206.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (118575009/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (395704479/1250000000) := sin_encl2 _ (319/1024) (iadd (118575009/400000000) (395704479/1250000000) (imul_nn (3064920031/10000000000) (1532545513/5000000000) pt206.2 hd24.1 (by norm_num)) (imul_px (-50272403/5000000000) (50272403/5000000000) pt206.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1185721251/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1193881689/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (118575009/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (395704479/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (233185899/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (95089627/500000000) := imul_nn (233185899/1250000000) (95089627/500000000) hp24 hc24 (by norm_num)
  have hi24 : (291489463/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (31516851/500000000) := imul_nn (291489463/5000000000) (31516851/500000000) hp24 hs24 (by norm_num)
  have hS24 : (1985924631/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3007824789/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1881917817/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-398272893/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp210 rp211 h1 h2
  have hx25r : (11482132426779610559/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (183801028475850421999/4096000000000000000) := imul_nn (11482132426779610559/256000000000000000) (183801028475850421999/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (227995/262144) (233573/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1803/2048) (2789/262144) (by norm_num) hx25
  have hc25r : (1571566217/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6450676369/10000000000) := cos_encl2 _ (1803/2048) (isub (1571566217/2500000000) (6450676369/10000000000) (imul_nn (6368290397/10000000000) (159216271/250000000) pt209.1 hd25.1 (by norm_num)) (imul_px (-82025529/10000000000) (82025529/10000000000) pt209.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1910389763/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3888754989/5000000000) := sin_encl2 _ (1803/2048) (iadd (1910389763/2500000000) (3888754989/5000000000) (imul_nn (7709316343/10000000000) (7709752687/10000000000) pt209.2 hd25.1 (by norm_num)) (imul_px (-67757291/10000000000) (67757291/10000000000) pt209.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1571566217/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (6450676369/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1910389763/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (3888754989/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1210710333/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1258097161/10000000000) := imul_nn (1210710333/10000000000) (1258097161/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (735867379/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1516873993/10000000000) := imul_nn (735867379/5000000000) (1516873993/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (799158741/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (85318439/200000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-410183059/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (720328207/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp213 rp214 h1 h2
  have hx26r : (92976300905492064369/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186040570417615977481/4096000000000000000) := imul_nn (92976300905492064369/2048000000000000000) (186040570417615977481/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1485079/1048576) (1508073/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2923/2048) (11497/1048576) (by norm_num) hx26
  have hc26r : (660987543/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (192386679/1250000000) := cos_encl2 _ (2923/2048) (isub (660987543/5000000000) (192386679/1250000000) (imul_nn (1430491263/10000000000) (286115451/2000000000) pt212.1 hd26.1 (by norm_num)) (imul_px (-108516177/10000000000) (108516177/10000000000) pt212.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9880863141/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2478207219/2500000000) := sin_encl2 _ (2923/2048) (iadd (9880863141/10000000000) (2478207219/2500000000) (imul_nn (4948274277/5000000000) (9897143463/10000000000) pt212.2 hd26.1 (by norm_num)) (imul_px (-15685413/10000000000) (15685413/10000000000) pt212.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (660987543/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (192386679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9880863141/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2478207219/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (124774143/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (73563811/2500000000) := imul_nn (124774143/5000000000) (73563811/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1865203429/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1895207799/10000000000) := imul_nn (1865203429/10000000000) (1895207799/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (13784733/40000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2280088597/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (145502037/1000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1307768003/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-2244462213/10000000000) (-336541333/2000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (2534296649/1250000000) (18231167173/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (1622063859/2500000000) (956329543/1250000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (4903633283/2000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (1697210561/400000000) := iadd (4903633283/2000000000) (1697210561/400000000) (iadd (18029910979/10000000000) (34779627681/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (480194001/100000000) (63571942861/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-80458383/625000000) (-142091833/2000000000) hM hI26 (by norm_num)
  have f3 := icmul (24247644577/5000000000) (24637701387/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-545543509/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (3272797567/2000000000) := isub (-545543509/10000000000) (3272797567/2000000000) (isub (9745971853/2000000000) (64859276989/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-144828753/10000000000) (-121849749/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (1624368599/625000000) (26420473763/10000000000) hT hi26 (by norm_num)
  have hY := iadd (25845068831/10000000000) (13149312007/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3477226287/10000000000) (4102116379/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-932797589/10000000000) (-910743861/10000000000) hM hi26 (by norm_num)
  have hYI := isub (1096992537/2500000000) (314682123/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-389188496709/2000000000) (-972032986879/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2177200317/10000000000) (3267345429/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-57260378031/10000000000) (-24256916581/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (406092149/10000000000) (309614927/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-28427142941/5000000000) (-11973650827/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2716583/500000000) (96143353/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-184398268561/5000000000) (-72521570409/2000000000) hw hi26 (by norm_num)
  have hZI := isub (72532436741/2000000000) (14755707219/400000000) g3 g4 (by norm_num)
  have hPR2 : (2796657283/2500000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (29354221267/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-19006217/100000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (1919043887/1250000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2796657283/2500000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (65/128) (131/256) (57101/4096) (400949/2097152) (2796657283/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp215 rp216 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-852935957/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3398726587/5000000000) := imul_px (-852935957/1250000000) (-3398726587/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-827348131/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1618746051/10000000000) := imul_px (-827348131/5000000000) (-1618746051/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (397064043/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1601273413/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-827348131/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1618746051/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp217 rp218 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt143.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5266997679/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5227659/10000000) := imul_px (-5266997679/10000000000) (-5227659/10000000) hp3 hc3 (by norm_num)
  have hi3 : (6778153/31250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2218574593/10000000000) := imul_nn (6778153/31250000) (2218574593/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-418097067/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1012556087/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (257156349/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (299914271/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp219 rp220 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4348212757/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4392644743/10000000000) := imul_nn (4348212757/10000000000) (4392644743/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2202957557/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (563916847/2500000000) := imul_nn (2202957557/10000000000) (563916847/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1128863711/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2367532569/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (543454051/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (285549593/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp221 rp222 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-497517337/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-49181189/125000000) := imul_px (-497517337/1250000000) (-49181189/125000000) hp5 hc5 (by norm_num)
  have hi5 : (-378608199/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-918681733/5000000000) := imul_px (-378608199/2000000000) (-918681733/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-861205637/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1566962551/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (41211463/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (63633279/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp223 rp224 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3915057977/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (395038483/1000000000) := imul_nn (3915057977/10000000000) (395038483/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-165361733/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-121830849/2000000000) := imul_px (-165361733/2500000000) (-121830849/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2192646703/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2383422279/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20347791/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (408978219/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp225 rp226 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1520086683/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-3661533/25000000) := imul_px (-1520086683/10000000000) (-3661533/25000000) hp7 hc7 (by norm_num)
  have hi7 : (835433213/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (211683751/625000000) := imul_nn (835433213/2500000000) (211683751/625000000) hp7 hs7 (by norm_num)
  have hS7 : (33628001/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (918809079/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (175225759/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (759183647/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp227 rp228 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1318913549/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2585457731/10000000000) := imul_px (-1318913549/5000000000) (-2585457731/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-22608773/100000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2206325749/10000000000) := imul_px (-22608773/100000000) (-2206325749/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-982633539/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-416662163/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (31090947/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (794796243/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp229 rp230 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (561112497/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1148892963/5000000000) := imul_nn (561112497/2500000000) (1148892963/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2330003451/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2276863191/10000000000) := imul_px (-2330003451/10000000000) (-2276863191/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (27918291/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (315568637/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1086365571/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-137454141/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp231 rp232 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2364198537/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2415652123/10000000000) := imul_nn (2364198537/10000000000) (2415652123/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (94534743/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (194524251/1000000000) := imul_nn (94534743/500000000) (194524251/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2643381447/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3046789397/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (804329289/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (251594361/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp233 rp234 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt167.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt167.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt167.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt167.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-78302957/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2398317/20000000) := imul_px (-78302957/625000000) (-2398317/20000000) hp11 hc11 (by norm_num)
  have hi11 : (2625677421/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2670087719/10000000000) := imul_nn (2625677421/10000000000) (2670087719/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (278106827/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1847630897/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (343000671/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (982014881/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp235 rp236 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt170.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt170.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt170.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt170.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-559527773/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-10808673/39062500) := imul_px (-559527773/2000000000) (-10808673/39062500) hp12 hc12 (by norm_num)
  have hi12 : (-235301071/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-46732917/2500000000) := imul_px (-235301071/10000000000) (-46732917/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-140710473/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-919389391/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3194705639/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (233820491/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp237 rp238 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1019664259/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-966485743/10000000000) := imul_px (-1019664259/10000000000) (-966485743/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2508182261/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1232961641/5000000000) := imul_px (-2508182261/10000000000) (-1232961641/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2426768989/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-942937567/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (343261689/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (637602287/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp239 rp240 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt176.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt176.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt176.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt176.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (770440471/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (796586609/5000000000) := imul_nn (770440471/5000000000) (796586609/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2071471649/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-126417013/625000000) := imul_px (-2071471649/10000000000) (-126417013/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-885888047/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-73175479/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1384948271/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-373733817/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp241 rp242 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt179.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt179.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt179.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt179.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2471546659/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (124995559/500000000) := imul_nn (2471546659/10000000000) (124995559/500000000) hp15 hc15 (by norm_num)
  have hi15 : (21620529/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (16545877/1250000000) := imul_nn (21620529/2500000000) (16545877/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (396414653/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (137950579/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-259693231/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-307550309/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp243 rp244 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt182.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (693691947/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1438965369/10000000000) := imul_nn (693691947/5000000000) (1438965369/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (962443997/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (986170239/5000000000) := imul_nn (962443997/5000000000) (986170239/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1486521253/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3646174633/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (626421839/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (67861993/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp245 rp246 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt185.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt185.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt185.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt185.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-264294611/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-239934801/5000000000) := imul_px (-264294611/5000000000) (-239934801/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2260676429/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2295534689/10000000000) := imul_nn (2260676429/10000000000) (2295534689/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (611113321/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3166305031/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (721774567/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3652774549/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp247 rp248 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt188.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt188.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt188.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt188.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1946193327/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1901241849/10000000000) := imul_px (-1946193327/10000000000) (-1901241849/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (73234433/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (611255153/5000000000) := imul_nn (73234433/625000000) (611255153/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (498259957/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (632531591/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1014712299/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (975056971/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp249 rp250 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt191.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt191.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt191.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt191.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-87106987/400000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2144134217/10000000000) := imul_px (-87106987/400000000) (-2144134217/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-227989717/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-204037673/5000000000) := imul_px (-227989717/5000000000) (-204037673/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-839707359/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-175814207/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1801434881/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4467209509/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp251 rp252 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171059308552257602587/4096000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (171059308552257602587/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (532645/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4151/1024) (1317/131072) (by norm_num) hx20
  have hc20r : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-604095173/1000000000) := cos_encl2 _ (4151/1024) (isub (-6200178907/10000000000) (-604095173/1000000000) (imul_py (-6120719807/10000000000) (-612041083/1000000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-794591/100000000) (794591/100000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7846120893/10000000000) := sin_encl2 _ (4151/1024) (iadd (-796952101/1000000000) (-7846120893/10000000000) (imul_py (-988502569/1250000000) (-7907621351/10000000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-30750229/5000000000) (30750229/5000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-604095173/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7846120893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1338576151/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-257805071/2000000000) := imul_px (-1338576151/10000000000) (-257805071/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-172056499/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-334842893/2000000000) := imul_px (-172056499/1000000000) (-334842893/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3017990869/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-216809639/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (470576193/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (698248761/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp253 rp254 h1 h2
  have hx21r : (86881536805286440297/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1086532973228102477/25600000000000000) := imul_nn (86881536805286440297/2048000000000000000) (1086532973228102477/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4952641/1048576) (4974015/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4847/1024) (10687/1048576) (by norm_num) hx21
  have hc21r : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155987899/5000000000) := cos_encl2 _ (4847/1024) (isub (108171521/10000000000) (155987899/5000000000) (imul_nn (210068203/10000000000) (52519779/2500000000) pt197.1 hd21.1 (by norm_num)) (imul_nx (-50948341/5000000000) (50948341/5000000000) pt197.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997566361/5000000000) := sin_encl2 _ (4847/1024) (iadd (-1999986841/2000000000) (-4997566361/5000000000) (imul_py (-1999558619/2000000000) (-1249659229/1250000000) pt197.2 hd21.1 (by norm_num)) (imul_px (-214111/1000000000) (214111/1000000000) pt197.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (155987899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4997566361/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (22508329/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (65692663/10000000000) := imul_nn (22508329/10000000000) (65692663/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2105683539/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1039893577/5000000000) := imul_px (-2105683539/10000000000) (-1039893577/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-149774127/500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2102403727/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-223378767/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (71320789/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp255 rp256 h1 h2
  have hx22r : (88209078491459353301/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176501615129264421513/4096000000000000000) := imul_nn (88209078491459353301/2048000000000000000) (176501615129264421513/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2816245/524288) (2827019/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5511/1024) (5387/524288) (by norm_num) hx22
  have hc22r : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143048059/5000000000) := cos_encl2 _ (5511/1024) (isub (3062312207/5000000000) (3143048059/5000000000) (imul_nn (6205196481/10000000000) (6205524051/10000000000) pt200.1 hd22.1 (by norm_num)) (imul_nx (-80572067/10000000000) (80572067/10000000000) pt200.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-243046087/312500000) := sin_encl2 _ (5511/1024) (iadd (-3952705419/5000000000) (-243046087/312500000) (imul_py (-7841649779/10000000000) (-7841235843/10000000000) pt200.2 hd22.1 (by norm_num)) (imul_px (-63761059/10000000000) (63761059/10000000000) pt200.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3143048059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-243046087/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (62210317/500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (646261711/5000000000) := imul_nn (62210317/500000000) (646261711/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1625480819/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-315995979/2000000000) := imul_px (-1625480819/10000000000) (-315995979/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-8756381/50000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-161976061/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-924429793/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-173354401/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp257 rp258 h1 h2
  have hx23r : (44738799219971607311/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179039855223821613747/4096000000000000000) := imul_nn (44738799219971607311/1024000000000000000) (179039855223821613747/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3141071/524288) (3151921/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12291/2048) (5425/524288) (by norm_num) hx23
  have hc23r : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9634552143/10000000000) := cos_encl2 _ (12291/2048) (isub (9576504747/10000000000) (9634552143/10000000000) (imul_nn (4802635663/5000000000) (2401446391/2500000000) pt203.1 hd23.1 (by norm_num)) (imul_nx (-28766579/10000000000) (28766579/10000000000) pt203.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2680543581/10000000000) := sin_encl2 _ (12291/2048) (iadd (-1439740789/5000000000) (-2680543581/10000000000) (imul_py (-556017399/2000000000) (-694984541/2500000000) pt203.2 hd23.1 (by norm_num)) (imul_px (-99394583/10000000000) (99394583/10000000000) pt203.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9634552143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2680543581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1901366363/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1936467217/10000000000) := imul_nn (1901366363/10000000000) (1936467217/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-144688139/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-532208309/10000000000) := imul_px (-144688139/2500000000) (-532208309/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (150090163/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (35205841/312500000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1213806071/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-699490157/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp259 rp260 h1 h2
  have hx24r : (90692122156612367537/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181470051766749284143/4096000000000000000) := imul_nn (90692122156612367537/2048000000000000000) (181470051766749284143/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (78895/262144) (84433/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (319/1024) (2769/262144) (by norm_num) hx24
  have hc24r : (1185721251/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1193881689/1250000000) := cos_encl2 _ (319/1024) (isub (1185721251/1250000000) (1193881689/1250000000) (imul_nn (1189768281/1250000000) (1189834659/1250000000) pt206.1 hd24.1 (by norm_num)) (imul_px (-404703/125000000) (404703/125000000) pt206.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (118575009/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (395704479/1250000000) := sin_encl2 _ (319/1024) (iadd (118575009/400000000) (395704479/1250000000) (imul_nn (3064920031/10000000000) (1532545513/5000000000) pt206.2 hd24.1 (by norm_num)) (imul_px (-50272403/5000000000) (50272403/5000000000) pt206.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1185721251/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1193881689/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (118575009/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (395704479/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1842471619/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1878328801/10000000000) := imul_nn (1842471619/10000000000) (1878328801/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (35986649/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (311280057/5000000000) := imul_nn (35986649/625000000) (311280057/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (996280891/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3004915713/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-925912879/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-3882101/50000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp261 rp262 h1 h2
  have hx25r : (11482132426779610559/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (183801028475850421999/4096000000000000000) := imul_nn (11482132426779610559/256000000000000000) (183801028475850421999/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (227995/262144) (233573/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1803/2048) (2789/262144) (by norm_num) hx25
  have hc25r : (1571566217/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6450676369/10000000000) := cos_encl2 _ (1803/2048) (isub (1571566217/2500000000) (6450676369/10000000000) (imul_nn (6368290397/10000000000) (159216271/250000000) pt209.1 hd25.1 (by norm_num)) (imul_px (-82025529/10000000000) (82025529/10000000000) pt209.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1910389763/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3888754989/5000000000) := sin_encl2 _ (1803/2048) (iadd (1910389763/2500000000) (3888754989/5000000000) (imul_nn (7709316343/10000000000) (7709752687/10000000000) pt209.2 hd25.1 (by norm_num)) (imul_px (-67757291/10000000000) (67757291/10000000000) pt209.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1571566217/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (6450676369/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1910389763/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (3888754989/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (47823303/400000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (310594319/2500000000) := imul_nn (47823303/400000000) (310594319/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (726672757/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (14979207/100000000) := imul_nn (726672757/5000000000) (14979207/100000000) hp25 hs25 (by norm_num)
  have hS25 : (3188144357/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4247292989/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-99620061/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (1443001/20000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp263 rp264 h1 h2
  have hx26r : (92976300905492064369/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186040570417615977481/4096000000000000000) := imul_nn (92976300905492064369/2048000000000000000) (186040570417615977481/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1485079/1048576) (1508073/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2923/2048) (11497/1048576) (by norm_num) hx26
  have hc26r : (660987543/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (192386679/1250000000) := cos_encl2 _ (2923/2048) (isub (660987543/5000000000) (192386679/1250000000) (imul_nn (1430491263/10000000000) (286115451/2000000000) pt212.1 hd26.1 (by norm_num)) (imul_px (-108516177/10000000000) (108516177/10000000000) pt212.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9880863141/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2478207219/2500000000) := sin_encl2 _ (2923/2048) (iadd (9880863141/10000000000) (2478207219/2500000000) (imul_nn (4948274277/5000000000) (9897143463/10000000000) pt212.2 hd26.1 (by norm_num)) (imul_px (-15685413/10000000000) (15685413/10000000000) pt212.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (660987543/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (192386679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9880863141/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2478207219/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (123196177/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (14526701/500000000) := imul_nn (123196177/5000000000) (14526701/500000000) hp26 hc26 (by norm_num)
  have hi26 : (1841614991/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1871240533/10000000000) := imul_nn (1841614991/10000000000) (1871240533/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3434536711/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4537827009/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1443134747/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2592741033/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-443147169/2000000000) (-1663603719/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (10054378973/5000000000) (18072278531/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (1601550301/2500000000) (188847113/250000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (4859844661/2000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (42034837863/10000000000) := iadd (4859844661/2000000000) (42034837863/10000000000) (iadd (17893022101/10000000000) (34480953343/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4785711627/1000000000) (63260366221/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1265986833/10000000000) (-699018393/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (23940994883/5000000000) (24326126929/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-19223839/2000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (2080545411/1250000000) := isub (-19223839/2000000000) (2080545411/1250000000) (isub (48556134663/10000000000) (32263176527/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-28372463/2000000000) (-14918287/1250000000) hM hr26 (by norm_num)
  have u2 := imul_nn (12830607177/5000000000) (1043454157/400000000) hT hi26 (by norm_num)
  have hY := iadd (25519352039/10000000000) (25967007629/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (429156409/1250000000) (4050240009/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-913691667/10000000000) (-892032261/10000000000) hM hi26 (by norm_num)
  have hYI := isub (4325283533/10000000000) (1240982919/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-972970784009/5000000000) (-1944065058231/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (816450119/2500000000) (1089115143/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-11307244529/2000000000) (-23950138301/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (601434711/10000000000) (815198561/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-27967393967/5000000000) (-47085078041/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (40233413/5000000000) (126570001/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-364132473693/10000000000) (-358021935471/10000000000) hw hi26 (by norm_num)
  have hZI := isub (358102402297/10000000000) (182129521847/5000000000) g3 g4 (by norm_num)
  have hPR2 : (11136441323/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (29124248133/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-357580231/2500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (15649218457/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11136441323/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (131/256) (33/64) (57101/4096) (791757/4194304) (11136441323/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6835061487/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1361650273/2000000000) := imul_px (-6835061487/10000000000) (-1361650273/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-845196239/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1651915443/10000000000) := imul_px (-845196239/5000000000) (-1651915443/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3164938513/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (638349727/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-845196239/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1651915443/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2652244549/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-13162941/25000000) := imul_px (-2652244549/5000000000) (-13162941/25000000) hp3 hc3 (by norm_num)
  have hi3 : (2142261867/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2192040139/10000000000) := imul_nn (2142261867/10000000000) (2192040139/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-427910117/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-414685553/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (451869389/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (67515587/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4350728483/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (219781347/500000000) := imul_nn (4350728483/10000000000) (219781347/500000000) hp4 hc4 (by norm_num)
  have hi4 : (28195157/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (144284963/625000000) := imul_nn (28195157/125000000) (144284963/625000000) hp4 hs4 (by norm_num)
  have hS4 : (1105588949/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (92887967/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2707481949/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (356085513/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3985705289/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3939937283/10000000000) := imul_px (-3985705289/10000000000) (-3939937283/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-77809041/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-945085361/5000000000) := imul_px (-77809041/400000000) (-945085361/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1774527391/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-404434527/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (190563981/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (479256691/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (790018431/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (797008449/2000000000) := imul_nn (790018431/2000000000) (797008449/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-77394533/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-567461221/10000000000) := imul_px (-77394533/1250000000) (-567461221/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (543891191/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2367304137/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7154983/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (391052161/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1574190629/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-759554407/5000000000) := imul_px (-1574190629/10000000000) (-759554407/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1673933947/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (848356349/2500000000) := imul_nn (1673933947/5000000000) (848356349/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (120274827/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (848195323/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1745483777/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3784477557/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1314257437/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-321913877/1250000000) := imul_px (-1314257437/5000000000) (-321913877/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-2315122633/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1130041181/5000000000) := imul_px (-2315122633/10000000000) (-1130041181/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2027140739/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1727115693/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1175844921/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (304879039/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (574425621/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1175626833/5000000000) := imul_nn (574425621/2500000000) (1175626833/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-144773047/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-141412893/625000000) := imul_px (-144773047/625000000) (-141412893/625000000) hp9 hs9 (by norm_num)
  have hS9 : (54112349/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (624137973/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1140523831/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-738211093/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp165 rp166 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (117796329/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (240797683/1000000000) := imul_nn (117796329/500000000) (240797683/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1944221561/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (999463963/5000000000) := imul_nn (1944221561/10000000000) (999463963/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (105059533/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3032114803/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (80369773/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1260716833/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1306767749/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-50061299/400000000) := imul_px (-1306767749/10000000000) (-50061299/400000000) hp11 hc11 (by norm_num)
  have hi11 : (1315127361/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2676027847/10000000000) := imul_nn (1315127361/5000000000) (2676027847/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (10310317/78125000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (222572791/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (858488113/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (98418617/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp171 rp172 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2821492143/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-697463083/2500000000) := imul_px (-2821492143/10000000000) (-697463083/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-70764933/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-23377143/1000000000) := imul_px (-70764933/2500000000) (-23377143/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1501771567/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-252317501/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (39386159/125000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (14811893/40000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp174 rp175 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-123290489/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-186734899/2000000000) := imul_px (-123290489/1250000000) (-186734899/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-509948949/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2507992867/10000000000) := imul_px (-509948949/2000000000) (-2507992867/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2488095479/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1942944499/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (24045919/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1194980383/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (159183483/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1644917727/10000000000) := imul_nn (159183483/1000000000) (1644917727/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-129118439/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-15749703/78125000) := imul_px (-129118439/625000000) (-15749703/78125000) hp14 hs14 (by norm_num)
  have hS14 : (-896260649/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-74506693/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1464747049/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-820981601/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (249501561/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1262250993/5000000000) := imul_nn (249501561/1000000000) (1262250993/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (66164223/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (11223771/625000000) := imul_nn (66164223/5000000000) (11223771/625000000) hp15 hs15 (by norm_num)
  have hS15 : (1598754961/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1113237607/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1332418603/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-128280253/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp183 rp184 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1365691753/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1417852579/10000000000) := imul_nn (1365691753/10000000000) (1417852579/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (49305859/250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (126234783/625000000) := imul_nn (49305859/250000000) (126234783/625000000) hp16 hs16 (by norm_num)
  have hS16 : (1482223357/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3644327793/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (639815757/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1378355263/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-576995913/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-21119239/400000000) := imul_px (-576995913/10000000000) (-21119239/400000000) hp17 hc17 (by norm_num)
  have hi17 : (2275701223/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (577878497/2500000000) := imul_nn (2275701223/10000000000) (577878497/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2387450801/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1558173409/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (145775849/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3689869251/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp189 rp190 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1990768603/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1945747363/10000000000) := imul_px (-1990768603/10000000000) (-1945747363/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (11477647/100000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (599577123/5000000000) := imul_nn (11477647/100000000) (599577123/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (198341099/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (234119891/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (50791021/125000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4889023497/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-548620281/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2159897323/10000000000) := imul_px (-548620281/2500000000) (-2159897323/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-502796489/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-454339041/10000000000) := imul_px (-502796489/10000000000) (-454339041/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-898899463/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-247324467/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3560485191/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (554335557/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp195 rp196 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-5157773/39062500) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-635279193/5000000000) := imul_px (-5157773/39062500) (-635279193/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-883050533/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-53746757/312500000) := imul_px (-883050533/5000000000) (-53746757/312500000) hp20 hs20 (by norm_num)
  have hS20 : (-1559094407/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1129928127/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14355073/80000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (339348529/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp198 rp199 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (32409203/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (10920883/1000000000) := imul_nn (32409203/5000000000) (10920883/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2129990553/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2102927421/10000000000) := imul_px (-2129990553/10000000000) (-2102927421/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-381671301/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-16801933/78125000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-83901607/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (611860811/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp201 rp202 h1 h2
  have hx22r : (176501615129159355673/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (22073134159438140033/512000000000000000) := imul_nn (176501615129159355673/4096000000000000000) (22073134159438140033/512000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5654025/1048576) (5675511/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (1383/256) (10743/1048576) (by norm_num) hx22
  have hc22r : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (402752661/625000000) := cos_encl2 _ (1383/256) (isub (6285669323/10000000000) (402752661/625000000) (imul_nn (159117223/250000000) (6365022979/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-79019597/10000000000) (79019597/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7647131541/10000000000) := sin_encl2 _ (1383/256) (iadd (-7777959769/10000000000) (-7647131541/10000000000) (imul_py (-7712748051/10000000000) (-7712343259/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-32605859/5000000000) (32605859/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (402752661/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7647131541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1292433791/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1341095657/10000000000) := imul_nn (1292433791/10000000000) (1341095657/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1618702537/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-786186061/5000000000) := imul_px (-1618702537/10000000000) (-786186061/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1760936617/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-809551767/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-390861793/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-960511311/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp204 rp205 h1 h2
  have hx23r : (89519927611858245403/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (22390564195956465627/512000000000000000) := imul_nn (89519927611858245403/2048000000000000000) (22390564195956465627/512000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1575873/262144) (1581375/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12333/2048) (2751/262144) (by norm_num) hx23
  have hc23r : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9687876779/10000000000) := cos_encl2 _ (12333/2048) (isub (2408285407/2500000000) (9687876779/10000000000) (imul_nn (483012161/500000000) (9660775187/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-3387699/1250000000) (3387699/1250000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1240498969/5000000000) := sin_encl2 _ (12333/2048) (iadd (-2683904981/10000000000) (-1240498969/5000000000) (imul_py (-2582522563/10000000000) (-645595089/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-50691209/5000000000) (50691209/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9687876779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1240498969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1936180843/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1971181237/10000000000) := imul_nn (1936180843/10000000000) (1971181237/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-109218217/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-24932991/500000000) := imul_px (-109218217/2000000000) (-24932991/500000000) hp23 hs23 (by norm_num)
  have hS23 : (87622113/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (116162947/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-50008001/200000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1459171131/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp207 rp208 h1 h2
  have hx24r : (181470051766644104101/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22694482402521087863/512000000000000000) := imul_nn (181470051766644104101/4096000000000000000) (22694482402521087863/512000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (168773/524288) (179899/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (681/2048) (5563/524288) (by norm_num) hx24
  have hc24r : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9486864701/10000000000) := cos_encl2 _ (681/2048) (isub (1883412263/2000000000) (9486864701/10000000000) (imul_nn (2362924241/2500000000) (2363057263/2500000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-34635649/10000000000) (34635649/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (841137361/2500000000) := sin_encl2 _ (681/2048) (iadd (197736151/625000000) (841137361/2500000000) (imul_nn (3264072053/10000000000) (3264255807/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-100293637/10000000000) (100293637/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9486864701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (841137361/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1851974827/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1889011353/10000000000) := imul_nn (1851974827/10000000000) (1889011353/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (622193887/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (669944423/10000000000) := imul_nn (622193887/10000000000) (669944423/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2027219053/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3050640823/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1878206163/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-197306677/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp210 rp211 h1 h2
  have hx25r : (22975128559468148107/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22985992265390235959/512000000000000000) := imul_nn (22975128559468148107/512000000000000000) (22985992265390235959/512000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (233569/262144) (239263/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1847/2048) (2847/262144) (by norm_num) hx25
  have hc25r : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143376247/5000000000) := cos_encl2 _ (1847/2048) (isub (305799549/500000000) (3143376247/5000000000) (imul_nn (6201188869/10000000000) (1240310921/2000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-85197889/10000000000) (85197889/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7912141017/10000000000) := sin_encl2 _ (1847/2048) (iadd (1944243777/2500000000) (7912141017/10000000000) (imul_nn (392216337/500000000) (1568957877/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-4209477/625000000) (4209477/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (3143376247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (7912141017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1177916239/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (245225307/2000000000) := imul_nn (1177916239/10000000000) (245225307/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (1497815367/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (771565769/5000000000) := imul_nn (1497815367/10000000000) (771565769/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (801283823/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2138383679/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-95097699/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (75390483/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp213 rp214 h1 h2
  have hx26r : (186040570417510683237/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (23266067378017822721/512000000000000000) := imul_nn (186040570417510683237/4096000000000000000) (23266067378017822721/512000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1507599/1048576) (1530609/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2967/2048) (11505/1048576) (by norm_num) hx26
  have hc26r : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (663266673/5000000000) := cos_encl2 _ (2967/2048) (isub (554326201/5000000000) (663266673/5000000000) (imul_nn (1217556227/10000000000) (1217629521/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-4356153/400000000) (4356153/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9938951951/10000000000) := sin_encl2 _ (2967/2048) (iadd (4955817391/5000000000) (9938951951/10000000000) (imul_nn (4962497321/5000000000) (9925592091/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-667993/500000000) (667993/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (663266673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9938951951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (52319879/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (126808219/5000000000) := imul_nn (52319879/2500000000) (126808219/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (187101217/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1900202201/10000000000) := imul_nn (187101217/1000000000) (1900202201/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (426801851/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1132595949/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (745310687/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2654107031/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp265 rp266 h1 h2
  have hx27r : (23524447610707403723/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23535571060143340289/512000000000000000) := imul_nn (23524447610707403723/512000000000000000) (23535571060143340289/512000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1029489/524288) (1041039/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (1011/512) (5775/524288) (by norm_num) hx27
  have hc27r : (-806113107/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1913873577/5000000000) := cos_encl2 _ (1011/512) (isub (-806113107/2000000000) (-1913873577/5000000000) (imul_py (-3929275529/10000000000) (-98225929/250000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-50645003/5000000000) (50645003/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (571990983/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238975037/10000000000) := sin_encl2 _ (1011/512) (iadd (571990983/625000000) (9238975037/10000000000) (imul_nn (1149392057/1250000000) (9195694309/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-5410091/1250000000) (5410091/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-806113107/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1913873577/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (571990983/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (9238975037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-755965513/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-708740343/10000000000) := imul_px (-755965513/10000000000) (-708740343/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (211818111/1250000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1732845289/10000000000) := imul_nn (211818111/1250000000) (1732845289/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (531689859/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3821643453/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1592583131/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (6854613/15625000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp267 rp268 h1 h2
  have hx28r : (95136104867730153029/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2974409050895944833/64000000000000000) := imul_nn (95136104867730153029/2048000000000000000) (2974409050895944833/64000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2590899/1048576) (2614093/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5083/2048) (11597/1048576) (by norm_num) hx28
  have hc28r : (-1593958337/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7833749469/10000000000) := cos_encl2 _ (5083/2048) (isub (-1593958337/2000000000) (-7833749469/10000000000) (imul_py (-3951006109/5000000000) (-987691117/1250000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-67779467/10000000000) (67779467/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (3020352791/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (621586913/1000000000) := sin_encl2 _ (5083/2048) (iadd (3020352791/5000000000) (621586913/1000000000) (imul_nn (6128099949/10000000000) (6128474763/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-87394367/10000000000) (87394367/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1593958337/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7833749469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (3020352791/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (621586913/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-146744697/1000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-284748481/2000000000) := imul_px (-146744697/1000000000) (-284748481/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (1097866191/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (572251991/5000000000) := imul_nn (1097866191/10000000000) (572251991/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (47640093/400000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (299737631/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4283032453/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2765728151/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp269 rp270 h1 h2
  have hx29r : (24034494898500454291/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (192366876175518759/4096000000000000) := imul_nn (24034494898500454291/512000000000000000) (192366876175518759/4096000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3103859/1048576) (3127181/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6085/2048) (11661/1048576) (by norm_num) hx29
  have hc29r : (-9874026439/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9835700229/10000000000) := cos_encl2 _ (6085/2048) (isub (-9874026439/10000000000) (-9835700229/10000000000) (imul_py (-9855168037/10000000000) (-9854558631/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-9429201/5000000000) (9429201/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (158607581/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (225671913/1250000000) := sin_encl2 _ (6085/2048) (iadd (158607581/1000000000) (225671913/1250000000) (imul_nn (847836563/5000000000) (423944497/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27399329/2500000000) (27399329/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9874026439/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9835700229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (158607581/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (225671913/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-892977869/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1755773293/10000000000) := imul_px (-892977869/5000000000) (-1755773293/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (283130787/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (326545651/10000000000) := imul_nn (283130787/10000000000) (326545651/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-594953413/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (128425551/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (114154081/250000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5858001953/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-63209451/2000000000) (292828633/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (31827696187/5000000000) (81703109271/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-25896358201/5000000000) (-50917425497/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (11546628717/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (31078512407/10000000000) := iadd (11546628717/10000000000) (31078512407/10000000000) (iadd (63339345119/10000000000) (5124746119/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4148986643/5000000000) (1791185273/2000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2883235337/10000000000) (-1114785947/5000000000) hM hI29 (by norm_num)
  have f3 := icmul (8210792823/10000000000) (9469823879/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-15538225271/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (3628368879/10000000000) := isub (-15538225271/10000000000) (3628368879/10000000000) (isub (-379275087/625000000) (5919580851/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (428655589/5000000000) (87902509/1000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (123344811/312500000) (2277209467/5000000000) hT hi29 (by norm_num)
  have hY := iadd (480434513/1000000000) (679180503/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24909199073/10000000000) (-24476662793/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-20090211/1250000000) (-69123727/5000000000) hM hi29 (by norm_num)
  have hYI := isub (-24770951619/10000000000) (-4863188221/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947780799867/10000000000) (-1945903421043/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (435646057/2000000000) (3268890381/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (170828262871/5000000000) (347865029589/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (12334481/2000000000) (53372097/5000000000) hwi hi29 (by norm_num)
  have hZ := iadd (341718198147/10000000000) (347971773783/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-291904677/5000000000) (-23902991/625000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-6360393493/1000000000) (-27547258351/5000000000) hw hi29 (by norm_num)
  have hZI := isub (13627676837/2500000000) (31610743537/5000000000) g3 g4 (by norm_num)
  have hPR2 : (196237111/200000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (29676258733/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-805903689/2500000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (16195515629/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (196237111/200000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (65/128) (131/256) (7141/512) (758641/4194304) (196237111/200000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp215 rp216 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1704145027/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6789842317/10000000000) := imul_px (-1704145027/2500000000) (-6789842317/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-421455453/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1647448777/10000000000) := imul_px (-421455453/2500000000) (-1647448777/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (795854973/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3210157683/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-421455453/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1647448777/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp217 rp218 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1320443461/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5242629423/10000000000) := imul_px (-1320443461/2500000000) (-5242629423/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1066544047/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (136415827/625000000) := imul_nn (1066544047/5000000000) (136415827/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-65573561/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-101623587/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (223633141/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (107040891/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp219 rp220 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4327232183/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (874377533/2000000000) := imul_nn (4327232183/10000000000) (874377533/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1121715513/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2296091669/10000000000) := imul_nn (1121715513/5000000000) (2296091669/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2228878231/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (93576637/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (672674327/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (707824031/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp221 rp222 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1980363109/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-122351407/312500000) := imul_px (-1980363109/5000000000) (-122351407/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-966517487/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-18783247/100000000) := imul_px (-966517487/5000000000) (-18783247/100000000) hp5 hs5 (by norm_num)
  have hS5 : (-1731847987/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1575829099/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (378831167/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (29780357/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp223 rp224 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3922542019/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3957248103/10000000000) := imul_nn (3922542019/10000000000) (3957248103/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-614837887/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-563503431/10000000000) := imul_px (-614837887/10000000000) (-563503431/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (136918377/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (595354751/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (142824447/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (389467993/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp225 rp226 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-12498161/80000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1507605619/10000000000) := imul_px (-12498161/80000000) (-1507605619/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (415314591/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3367728799/10000000000) := imul_nn (415314591/1250000000) (3367728799/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (628423907/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (174762677/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (138613647/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (469649599/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp227 rp228 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-162953157/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-159654817/625000000) := imul_px (-162953157/625000000) (-159654817/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-287049197/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1120899289/5000000000) := imul_px (-287049197/1250000000) (-1120899289/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-395765321/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1680663687/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1168947599/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (757699107/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp229 rp230 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2278065807/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2331159561/10000000000) := imul_nn (2278065807/10000000000) (2331159561/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1148286389/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-44865391/200000000) := imul_px (-1148286389/5000000000) (-44865391/200000000) hp9 hs9 (by norm_num)
  have hS9 : (149619601/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (325247937/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1127625179/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-90983917/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp231 rp232 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2334831167/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1193207867/5000000000) := imul_nn (2334831167/10000000000) (1193207867/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1926812633/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (990514733/5000000000) := imul_nn (1926812633/10000000000) (990514733/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2634070369/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (379613951/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (399593727/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (125315813/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp233 rp234 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-258916969/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-19372881/156250000) := imul_px (-258916969/2000000000) (-19372881/156250000) hp11 hc11 (by norm_num)
  have hi11 : (2605732743/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2651079427/10000000000) := imul_nn (2605732743/10000000000) (2651079427/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (334871381/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (224630903/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3404920197/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3904237557/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp235 rp236 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2794237421/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2762903079/10000000000) := imul_px (-2794237421/10000000000) (-2762903079/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-56065093/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-231513259/10000000000) := imul_px (-56065093/2000000000) (-231513259/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1454751897/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-193171171/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (781148683/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1836362149/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp237 rp238 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-976490841/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-462183221/5000000000) := imul_px (-976490841/10000000000) (-462183221/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-504865057/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-248299001/1000000000) := imul_px (-504865057/2000000000) (-248299001/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1215621369/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1890222297/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (600269447/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (74358393/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp239 rp240 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (315101897/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (203505953/1250000000) := imul_nn (315101897/2000000000) (203505953/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-2044707423/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-124705433/625000000) := imul_px (-2044707423/10000000000) (-124705433/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-855733253/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-262174673/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-180554747/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-314669/3906250) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp241 rp242 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1234380941/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2497937779/10000000000) := imul_nn (1234380941/5000000000) (2497937779/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (16367003/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (44422673/2500000000) := imul_nn (16367003/1250000000) (44422673/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1613028629/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1117881553/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-5130867/39062500) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-156965487/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp243 rp244 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (168872591/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1402579447/10000000000) := imul_nn (168872591/1250000000) (1402579447/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (7803959/40000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1997999677/10000000000) := imul_nn (7803959/40000000) (1997999677/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2964009357/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3638342553/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (318743899/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1370137729/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp245 rp246 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-570645331/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-6527123/125000000) := imul_px (-570645331/10000000000) (-6527123/125000000) hp17 hc17 (by norm_num)
  have hi17 : (450130819/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1143036401/5000000000) := imul_nn (450130819/2000000000) (1143036401/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1196682013/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3116172713/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2888141893/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3656210531/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp247 rp248 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-19684183/100000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-240487791/1250000000) := imul_px (-19684183/100000000) (-240487791/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (1134878669/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (9485531/80000000) := imul_nn (1134878669/10000000000) (9485531/80000000) hp18 hs18 (by norm_num)
  have hS18 : (212472863/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (238454077/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2011510281/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2420950953/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp249 rp250 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2169385461/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-533799293/2500000000) := imul_px (-2169385461/10000000000) (-533799293/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-248523303/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-449143311/10000000000) := imul_px (-248523303/5000000000) (-449143311/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-348887947/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-942926787/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (881493489/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (878551719/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp251 rp252 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-326257151/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-313944203/2500000000) := imul_px (-326257151/2500000000) (-313944203/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1745554421/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-169988709/1000000000) := imul_px (-1745554421/10000000000) (-169988709/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3049468339/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2198703599/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (356083907/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (538574301/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp253 rp254 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (64052093/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (53958883/5000000000) := imul_nn (64052093/10000000000) (53958883/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-263101233/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2078065657/10000000000) := imul_px (-263101233/1250000000) (-2078065657/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1492708123/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2090785833/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-324390329/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (76850731/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp255 rp256 h1 h2
  have hx22r : (176501615129159355673/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (22073134159438140033/512000000000000000) := imul_nn (176501615129159355673/4096000000000000000) (22073134159438140033/512000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5654025/1048576) (5675511/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (1383/256) (10743/1048576) (by norm_num) hx22
  have hc22r : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (402752661/625000000) := cos_encl2 _ (1383/256) (isub (6285669323/10000000000) (402752661/625000000) (imul_nn (159117223/250000000) (6365022979/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-79019597/10000000000) (79019597/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7647131541/10000000000) := sin_encl2 _ (1383/256) (iadd (-7777959769/10000000000) (-7647131541/10000000000) (imul_py (-7712748051/10000000000) (-7712343259/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-32605859/5000000000) (32605859/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (402752661/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7647131541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (638461161/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (662499889/5000000000) := imul_nn (638461161/5000000000) (662499889/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-159927481/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-776750451/5000000000) := imul_px (-159927481/1000000000) (-776750451/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-427123481/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-153157211/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1923665139/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-469347527/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp257 rp258 h1 h2
  have hx23r : (89519927611858245403/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (22390564195956465627/512000000000000000) := imul_nn (89519927611858245403/2048000000000000000) (22390564195956465627/512000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1575873/262144) (1581375/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12333/2048) (2751/262144) (by norm_num) hx23
  have hc23r : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9687876779/10000000000) := cos_encl2 _ (12333/2048) (isub (2408285407/2500000000) (9687876779/10000000000) (imul_nn (483012161/500000000) (9660775187/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-3387699/1250000000) (3387699/1250000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1240498969/5000000000) := sin_encl2 _ (12333/2048) (iadd (-2683904981/10000000000) (-1240498969/5000000000) (imul_py (-2582522563/10000000000) (-645595089/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-50691209/5000000000) (50691209/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9687876779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1240498969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (3735569/19531250) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (973592519/5000000000) := imul_nn (3735569/19531250) (973592519/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-539443239/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-98517907/2000000000) := imul_px (-539443239/10000000000) (-98517907/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (51029351/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1181398983/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1231554189/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1431284589/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp259 rp260 h1 h2
  have hx24r : (181470051766644104101/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22694482402521087863/512000000000000000) := imul_nn (181470051766644104101/4096000000000000000) (22694482402521087863/512000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (168773/524288) (179899/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (681/2048) (5563/524288) (by norm_num) hx24
  have hc24r : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9486864701/10000000000) := cos_encl2 _ (681/2048) (isub (1883412263/2000000000) (9486864701/10000000000) (imul_nn (2362924241/2500000000) (2363057263/2500000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-34635649/10000000000) (34635649/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (841137361/2500000000) := sin_encl2 _ (681/2048) (iadd (197736151/625000000) (841137361/2500000000) (imul_nn (3264072053/10000000000) (3264255807/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-100293637/10000000000) (100293637/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9486864701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (841137361/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1829125963/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (233213163/1250000000) := imul_nn (1829125963/10000000000) (233213163/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (76814691/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (165419713/2500000000) := imul_nn (76814691/1250000000) (165419713/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (2033243367/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3047104287/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-36971817/200000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-769605737/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp261 rp262 h1 h2
  have hx25r : (22975128559468148107/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22985992265390235959/512000000000000000) := imul_nn (22975128559468148107/512000000000000000) (22985992265390235959/512000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (233569/262144) (239263/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1847/2048) (2847/262144) (by norm_num) hx25
  have hc25r : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143376247/5000000000) := cos_encl2 _ (1847/2048) (isub (305799549/500000000) (3143376247/5000000000) (imul_nn (6201188869/10000000000) (1240310921/2000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-85197889/10000000000) (85197889/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7912141017/10000000000) := sin_encl2 _ (1847/2048) (iadd (1944243777/2500000000) (7912141017/10000000000) (imul_nn (392216337/500000000) (1568957877/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-4209477/625000000) (4209477/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (3143376247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (7912141017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (581599121/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (605403061/5000000000) := imul_nn (581599121/5000000000) (605403061/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (184887531/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (761925079/5000000000) := imul_nn (184887531/1250000000) (761925079/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3196441609/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4257910409/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-184745301/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (754244421/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp263 rp264 h1 h2
  have hx26r : (186040570417510683237/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (23266067378017822721/512000000000000000) := imul_nn (186040570417510683237/4096000000000000000) (23266067378017822721/512000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1507599/1048576) (1530609/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2967/2048) (11505/1048576) (by norm_num) hx26
  have hc26r : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (663266673/5000000000) := cos_encl2 _ (2967/2048) (isub (554326201/5000000000) (663266673/5000000000) (imul_nn (1217556227/10000000000) (1217629521/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-4356153/400000000) (4356153/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9938951951/10000000000) := sin_encl2 _ (2967/2048) (iadd (4955817391/5000000000) (9938951951/10000000000) (imul_nn (4962497321/5000000000) (9925592091/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-667993/500000000) (667993/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (663266673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9938951951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (206632847/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (125204571/5000000000) := imul_nn (206632847/10000000000) (125204571/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1847350271/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (75046871/400000000) := imul_nn (1847350271/10000000000) (75046871/400000000) hp26 hs26 (by norm_num)
  have hS26 : (425384307/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4508319551/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1477859669/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (657604049/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp271 rp272 h1 h2
  have hx27r : (23524447610707403723/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23535571060143340289/512000000000000000) := imul_nn (23524447610707403723/512000000000000000) (23535571060143340289/512000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1029489/524288) (1041039/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (1011/512) (5775/524288) (by norm_num) hx27
  have hc27r : (-806113107/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1913873577/5000000000) := cos_encl2 _ (1011/512) (isub (-806113107/2000000000) (-1913873577/5000000000) (imul_py (-3929275529/10000000000) (-98225929/250000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-50645003/5000000000) (50645003/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (571990983/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238975037/10000000000) := sin_encl2 _ (1011/512) (iadd (571990983/625000000) (9238975037/10000000000) (imul_nn (1149392057/1250000000) (9195694309/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-5410091/1250000000) (5410091/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-806113107/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1913873577/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (571990983/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (9238975037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-149259023/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-699674287/10000000000) := imul_px (-149259023/2000000000) (-699674287/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (418217157/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1710678533/10000000000) := imul_nn (418217157/2500000000) (1710678533/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2656779341/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (238040329/625000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3150728297/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4341094729/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp273 rp274 h1 h2
  have hx28r : (95136104867730153029/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2974409050895944833/64000000000000000) := imul_nn (95136104867730153029/2048000000000000000) (2974409050895944833/64000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2590899/1048576) (2614093/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5083/2048) (11597/1048576) (by norm_num) hx28
  have hc28r : (-1593958337/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7833749469/10000000000) := cos_encl2 _ (5083/2048) (isub (-1593958337/2000000000) (-7833749469/10000000000) (imul_py (-3951006109/5000000000) (-987691117/1250000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-67779467/10000000000) (67779467/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (3020352791/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (621586913/1000000000) := sin_encl2 _ (5083/2048) (iadd (3020352791/5000000000) (621586913/1000000000) (imul_nn (6128099949/10000000000) (6128474763/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-87394367/10000000000) (87394367/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1593958337/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7833749469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (3020352791/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (621586913/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-362117433/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-702665253/5000000000) := imul_px (-362117433/2500000000) (-702665253/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (541834269/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (112970309/1000000000) := imul_nn (541834269/5000000000) (112970309/1000000000) hp28 hs28 (by norm_num)
  have hS28 : (1208309609/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1201657379/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (846879367/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5470797819/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-234698707/2000000000) (-292637483/5000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (11806069027/2000000000) (76302670363/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-2534822031/625000000) (-4918656771/1250000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (540615597/312500000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (36368141229/10000000000) := iadd (540615597/312500000) (36368141229/10000000000) (iadd (144642129/25000000) (75717395397/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8422325071/5000000000) (33519669311/10000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-1335643999/5000000000) (-1025517983/5000000000) hM hI28 (by norm_num)
  have f3 := icmul (3792839883/1250000000) (790792163/250000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-3184000103/2500000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (1169647649/2000000000) := isub (-3184000103/2500000000) (1169647649/2000000000) (isub (4723921527/2500000000) (36190957309/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (680706963/10000000000) (176815153/2500000000) hM hr28 (by norm_num)
  have u2 := imul_nn (7553534813/5000000000) (7878134537/5000000000) hT hi28 (by norm_num)
  have hY := iadd (15787776589/10000000000) (8231764843/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10101096051/5000000000) (-4897813551/2500000000) hT hr28 (by norm_num)
  have v2 := imul_py (-551612837/10000000000) (-131225487/2500000000) hM hi28 (by norm_num)
  have hYI := isub (-9838645077/5000000000) (-19039641367/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-97388994217/500000000) (-486475626379/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (816836357/2500000000) (1089630127/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (27346361527/1000000000) (282130020707/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (44258993/1250000000) (492383409/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (136908843607/5000000000) (70655601029/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-78914813/1250000000) (-22958501/500000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-110020647699/5000000000) (-52717833081/2500000000) hw hi28 (by norm_num)
  have hZI := isub (10512000691/500000000) (109791062689/5000000000) g3 g4 (by norm_num)
  have hPR2 : (9882867853/10000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (29315391043/10000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2590465403/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (16340401553/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9882867853/10000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 28 σ t (131/256) (33/64) (7141/512) (3049175/16777216) (9882867853/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp276 rp277 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt275.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt275.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt275.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt275.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-426248803/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6793828557/10000000000) := imul_px (-426248803/625000000) (-6793828557/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-794019257/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-387597897/2500000000) := imul_px (-794019257/5000000000) (-387597897/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (198751197/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3206171443/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-794019257/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-387597897/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp279 rp280 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt278.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt278.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt278.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt278.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5211734773/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5172869901/10000000000) := imul_px (-5211734773/10000000000) (-5172869901/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (34950557/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (456910687/2000000000) := imul_nn (34950557/156250000) (456910687/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2031715621/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-983349229/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (324398567/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (734161847/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp282 rp283 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt281.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt281.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt281.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt281.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (436420061/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (13775437/31250000) := imul_nn (436420061/1000000000) (13775437/31250000) hp4 hc4 (by norm_num)
  have hi4 : (527982893/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (216483887/1000000000) := imul_nn (527982893/2500000000) (216483887/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2332484989/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1220720691/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1380364353/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2899000717/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp285 rp286 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt284.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt284.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt284.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt284.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-159734727/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-493685183/1250000000) := imul_px (-159734727/400000000) (-493685183/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-448837893/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-108865963/625000000) := imul_px (-448837893/2500000000) (-108865963/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-830441593/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-754020041/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (482688567/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1157145309/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp288 rp289 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt287.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt287.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt287.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt287.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3871066723/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (15262133/39062500) := imul_nn (3871066723/10000000000) (15262133/39062500) hp6 hc6 (by norm_num)
  have hi6 : (-75014557/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-349043429/5000000000) := imul_px (-75014557/1000000000) (-349043429/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2210183537/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1199532983/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (53807891/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (459058451/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp291 rp292 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt290.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt290.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt290.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt290.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-56857597/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-4271491/31250000) := imul_px (-56857597/400000000) (-4271491/31250000) hp7 hc7 (by norm_num)
  have hi7 : (3354122867/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (212375083/625000000) := imul_nn (3354122867/10000000000) (212375083/625000000) hp7 hs7 (by norm_num)
  have hS7 : (197185903/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (516094423/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3569354431/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3857059779/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp294 rp295 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt293.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt293.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt293.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt293.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-167230041/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2624550177/10000000000) := imul_px (-167230041/625000000) (-2624550177/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1085435959/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2116890569/10000000000) := imul_px (-1085435959/5000000000) (-2116890569/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-471734261/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1592361331/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1398482513/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (174016921/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp297 rp298 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt296.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt296.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt296.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt296.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1079203971/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2211583543/10000000000) := imul_nn (1079203971/5000000000) (2211583543/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2373753119/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2321557829/10000000000) := imul_px (-2373753119/10000000000) (-2321557829/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (135735449/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (154805553/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-487635303/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-581388619/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp300 rp301 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt299.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt299.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt299.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt299.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (240065709/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (612766877/2500000000) := imul_nn (240065709/1000000000) (612766877/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1799875261/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (57944603/312500000) := imul_nn (1799875261/10000000000) (57944603/312500000) hp10 hs10 (by norm_num)
  have hS10 : (668031997/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (76757243/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (164920931/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1272838677/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp303 rp304 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt302.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt302.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt302.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt302.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-72347037/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-110389381/1000000000) := imul_px (-72347037/625000000) (-110389381/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2638762031/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (167628641/625000000) := imul_nn (2638762031/10000000000) (167628641/625000000) hp11 hs11 (by norm_num)
  have hS11 : (378643849/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (196639591/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1731683343/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3954896933/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp306 rp307 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt305.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt305.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt305.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt305.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1387625929/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2746367259/10000000000) := imul_px (-1387625929/5000000000) (-2746367259/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-71259031/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-19031653/2000000000) := imul_px (-71259031/5000000000) (-19031653/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-630338231/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-779971349/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (207553039/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (964934667/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp309 rp310 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt308.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt308.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt308.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt308.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1091691517/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1039417063/10000000000) := imul_px (-1091691517/10000000000) (-1039417063/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1224539093/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-481284757/2000000000) := imul_px (-1224539093/5000000000) (-481284757/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2352367979/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-454847103/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (435885219/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1453314883/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp312 rp313 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt311.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt311.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt311.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt311.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (726785991/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (301207/2000000) := imul_nn (726785991/5000000000) (301207/2000000) hp14 hc14 (by norm_num)
  have hi14 : (-2102590473/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2054632069/10000000000) := imul_px (-2102590473/10000000000) (-2054632069/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-898795997/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-78338353/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-246164007/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-300658593/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp315 rp316 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt314.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt314.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt314.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt314.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1224302923/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (247511579/1000000000) := imul_nn (1224302923/5000000000) (247511579/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1544719/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (21360387/5000000000) := imul_px (-1544719/10000000000) (21360387/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1549809849/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1080881189/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-616182377/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-139649103/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp318 rp319 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt317.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt317.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt317.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt317.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (288410811/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (186639653/1250000000) := imul_nn (288410811/2000000000) (186639653/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (462805659/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (949544023/5000000000) := imul_nn (462805659/2500000000) (949544023/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (93495747/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1827439801/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (309428941/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (670245817/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp321 rp322 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt320.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt320.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt320.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt320.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-87487867/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-389841893/10000000000) := imul_px (-87487867/2000000000) (-389841893/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2253645211/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1143353321/5000000000) := imul_nn (2253645211/10000000000) (1143353321/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2554424569/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3265037709/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2872503093/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (906799569/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp324 rp325 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt323.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt323.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt323.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt323.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-375660783/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-916525477/5000000000) := imul_px (-375660783/2000000000) (-916525477/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1230239261/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1280267729/10000000000) := imul_nn (1230239261/10000000000) (1280267729/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (338060327/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (286397351/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2051371177/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (981493201/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp327 rp328 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt326.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt326.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt326.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt326.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-541749943/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1067734199/5000000000) := imul_px (-541749943/2500000000) (-1067734199/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-183133043/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-20025499/625000000) := imul_px (-183133043/5000000000) (-20025499/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-745439559/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-703481643/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (934119067/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4587058021/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp330 rp331 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170897539009485638689/4096000000000000000) := imul_nn (8540832711899742699/204800000000000000) (170897539009485638689/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4219629/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8221/2048) (10477/1048576) (by norm_num) hx20
  have hc20r : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6351764969/10000000000) := cos_encl2 _ (8221/2048) (isub (-1301030857/2000000000) (-6351764969/10000000000) (imul_py (-257144803/400000000) (-6428299179/10000000000) pt329.1 hd20.1 (by norm_num)) (imul_nx (-7653421/1000000000) (7653421/1000000000) pt329.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595205251/10000000000) := sin_encl2 _ (8221/2048) (iadd (-3862026297/5000000000) (-7595205251/10000000000) (imul_py (-7659820099/10000000000) (-3829718873/5000000000) pt329.2 hd20.1 (by norm_num)) (imul_nx (-12846499/2000000000) (12846499/2000000000) pt329.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6351764969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595205251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-69403969/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-669789479/5000000000) := imul_px (-69403969/500000000) (-669789479/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-412042423/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1601818893/10000000000) := imul_px (-412042423/2500000000) (-1601818893/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1439479249/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2043060601/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (130519161/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (373154891/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp333 rp334 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1085505446905370519/25600000000000000) := imul_nn (8679933469946793331/204800000000000000) (1085505446905370519/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (613845/131072) (616491/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2403/512) (1323/131072) (by norm_num) hx21
  have hc21r : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89356259/10000000000) := cos_encl2 _ (2403/512) (isub (-18200199/625000000) (-89356259/10000000000) (imul_py (-190284569/10000000000) (-95137437/5000000000) pt332.1 hd21.1 (by norm_num)) (imul_nx (-20183723/2000000000) (20183723/2000000000) pt332.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999575943/1000000000) := sin_encl2 _ (2403/512) (iadd (-100001101/100000000) (-999575943/1000000000) (imul_py (-4999094713/5000000000) (-1249710013/1250000000) pt332.2 hd21.1 (by norm_num)) (imul_nx (-960337/5000000000) (960337/5000000000) pt332.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-89356259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-999575943/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-15148411/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-9186719/5000000000) := imul_px (-15148411/2500000000) (-9186719/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-520206457/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1027664279/5000000000) := imul_px (-520206457/2500000000) (-1027664279/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1469776071/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2061434039/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1870187/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (92991057/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp336 rp337 h1 h2
  have hx22r : (8812562034521870423/204800000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176334698836783024011/4096000000000000000) := imul_nn (8812562034521870423/204800000000000000) (176334698836783024011/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5589929/1048576) (5611607/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10939/2048) (10839/1048576) (by norm_num) hx22
  have hc22r : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5966304869/10000000000) := cos_encl2 _ (10939/2048) (isub (5798809487/10000000000) (5966304869/10000000000) (imul_nn (2941200017/5000000000) (2941357161/5000000000) pt335.1 hd22.1 (by norm_num)) (imul_nx (-83590547/10000000000) (83590547/10000000000) pt335.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4012697243/5000000000) := sin_encl2 _ (10939/2048) (iadd (-1018430537/1250000000) (-4012697243/5000000000) (imul_py (-505414713/625000000) (-4043101687/5000000000) pt335.2 hd22.1 (by norm_num)) (imul_px (-7601111/1250000000) (7601111/1250000000) pt335.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5966304869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4012697243/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1163879389/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1212045791/10000000000) := imul_nn (1163879389/10000000000) (1212045791/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-10344631/62500000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-805388697/5000000000) := imul_px (-10344631/62500000) (-805388697/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1775672753/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-106173531/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-411915053/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-85108353/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp339 rp340 h1 h2
  have hx23r : (4469647004805657653/102400000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178870538536161391209/4096000000000000000) := imul_nn (4469647004805657653/102400000000000000) (178870538536161391209/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6238461/1048576) (6260483/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6103/1024) (11011/1048576) (by norm_num) hx23
  have hc23r : (9448285697/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9515515639/10000000000) := cos_encl2 _ (6103/1024) (isub (9448285697/10000000000) (9515515639/10000000000) (imul_nn (948163927/1000000000) (4741081033/5000000000) pt338.1 hd23.1 (by norm_num)) (imul_nx (-33353573/10000000000) (33353573/10000000000) pt338.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-818956843/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3076509627/10000000000) := sin_encl2 _ (6103/1024) (iadd (-818956843/2500000000) (-3076509627/10000000000) (imul_py (-3176256061/10000000000) (-1588040469/5000000000) pt338.2 hd23.1 (by norm_num)) (imul_px (-99571311/10000000000) (99571311/10000000000) pt338.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9448285697/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9515515639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-818956843/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3076509627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (370614583/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1889260123/10000000000) := imul_nn (370614583/2000000000) (1889260123/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-650399859/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-603389529/10000000000) := imul_px (-650399859/10000000000) (-603389529/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (38700081/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (332759/3200000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2298060071/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1284256353/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-25184397/500000000) (-37188359/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-32006209197/10000000000) (-17878002257/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (8524135409/2000000000) (43452982829/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (2527694977/2500000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (25537792213/10000000000) := iadd (2527694977/2500000000) (25537792213/10000000000) (iadd (-32509897137/10000000000) (-2239398827/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (538739897/5000000000) (2896561077/2000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (154261261/2500000000) (1113122847/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-14959196757/10000000000) (-13877959167/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (6921158057/5000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (14412478549/5000000000) := isub (6921158057/5000000000) (14412478549/5000000000) (isub (-35643053/10000000000) (13865760341/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-915110373/10000000000) (-890343627/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-1811687537/2000000000) (-8399724351/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-4986774029/5000000000) (-4645033989/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12898219923/5000000000) (13156325957/5000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (72477453/2500000000) (39379679/1250000000) hM hi23 (by norm_num)
  have hYI := isub (12740701207/5000000000) (13011371051/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-97113316089/500000000) (-1940391550063/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4350280761/10000000000) (5440425873/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-366944630999/10000000000) (-359568702591/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-353845223/10000000000) (-52498277/2000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-183649238111/5000000000) (-44978899247/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (161227749/2000000000) (513918983/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (58540597173/5000000000) (126324974183/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-62759417719/5000000000) (-5802667819/500000000) g3 g4 (by norm_num)
  have hPR2 : (3356255579/2500000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (1826301877/625000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (376166673/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (3915943179/2500000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3356255579/2500000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (376166673/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (33/64) (133/256) (57047/4096) (832759/4194304) (3356255579/2500000000) (376166673/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp341 rp342 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt275.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt275.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt275.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt275.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1700384873/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6775458601/10000000000) := imul_px (-1700384873/2500000000) (-6775458601/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-395936107/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-48318733/312500000) := imul_px (-395936107/2500000000) (-48318733/312500000) hp2 hs2 (by norm_num)
  have hS2 : (799615127/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3224541399/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-395936107/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-48318733/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp343 rp344 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt278.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt278.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt278.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt278.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1037883293/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2575359387/5000000000) := imul_px (-1037883293/2000000000) (-2575359387/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (222725713/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (9099081/40000000) := imul_nn (222725713/1000000000) (9099081/40000000) hp3 hs3 (by norm_num)
  have hS3 : (-1990955957/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-15409419/80000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (321756351/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (364285397/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp345 rp346 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt281.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt281.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt281.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt281.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2170315739/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1096083279/2500000000) := imul_nn (2170315739/5000000000) (1096083279/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2100525957/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2153147381/10000000000) := imul_nn (2100525957/10000000000) (2153147381/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2349675521/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2458155741/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2744038659/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (115268727/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp347 rp348 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt284.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt284.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt284.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt284.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3968340967/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3924729621/10000000000) := imul_px (-3968340967/10000000000) (-3924729621/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-892049879/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-346187801/2000000000) := imul_px (-892049879/5000000000) (-346187801/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-809332723/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-36664347/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (959938901/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (115077917/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp349 rp350 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt287.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt287.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt287.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt287.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (384406703/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (484981949/1250000000) := imul_nn (384406703/1000000000) (484981949/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-744913613/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-346608941/5000000000) := imul_px (-744913613/10000000000) (-346608941/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (139087599/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (150830107/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (26878161/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (57195161/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp351 rp352 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt290.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt290.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt290.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt290.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-56427049/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1356526421/10000000000) := imul_px (-56427049/400000000) (-1356526421/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3328723717/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3372270331/10000000000) := imul_nn (3328723717/10000000000) (3372270331/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (814725359/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1056755291/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (708749801/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3829831619/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp353 rp354 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt293.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt293.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt293.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt293.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1327017177/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2603318053/10000000000) := imul_px (-1327017177/5000000000) (-2603318053/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2153309527/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-524941329/2500000000) := imul_px (-2153309527/10000000000) (-524941329/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-367861799/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-773281381/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (695219739/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1730066303/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp355 rp356 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt296.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt296.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt296.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt296.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (133747613/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (438536569/2000000000) := imul_nn (133747613/625000000) (438536569/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1176733241/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2301717387/10000000000) := imul_px (-1176733241/5000000000) (-2301717387/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (300652813/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (646120083/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-240756751/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-142912771/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp357 rp358 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt299.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt299.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt299.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt299.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1189580719/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2429120183/10000000000) := imul_nn (1189580719/5000000000) (2429120183/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (445939763/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (14356439/78125000) := imul_nn (445939763/2500000000) (14356439/78125000) hp10 hs10 (by norm_num)
  have hS10 : (2679814251/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1537620133/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (51295753/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (316493277/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp359 rp360 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt302.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt302.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt302.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt302.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1146760571/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-273400539/2500000000) := imul_px (-1146760571/10000000000) (-273400539/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2614160729/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1328526531/5000000000) := imul_nn (2614160729/10000000000) (1328526531/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (19163171/125000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (198163811/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3434892777/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (392302617/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp361 rp362 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt305.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt305.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt305.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt305.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2748443701/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-543967653/2000000000) := imul_px (-2748443701/10000000000) (-543967653/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-141141377/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-23559767/2500000000) := imul_px (-141141377/10000000000) (-23559767/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1215390021/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-147640031/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16468757/50000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1914393551/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp363 rp364 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt308.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt308.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt308.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt308.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1080808219/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1029054821/10000000000) := imul_px (-1080808219/10000000000) (-1029054821/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-121233141/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2382433467/10000000000) := imul_px (-121233141/500000000) (-2382433467/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-14351239/62500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-27613359/156250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (43454429/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (289270727/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp365 rp366 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt311.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt311.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt311.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt311.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (287732867/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1490589171/10000000000) := imul_nn (287732867/2000000000) (1490589171/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2081026397/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-508390007/2500000000) := imul_px (-2081026397/10000000000) (-508390007/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-171506781/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-55333161/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1211937817/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-587206393/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp367 rp368 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt314.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt314.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt314.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt314.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2422840213/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (24490711/100000000) := imul_nn (2422840213/10000000000) (24490711/100000000) hp15 hc15 (by norm_num)
  have hi15 : (-95529/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1056781/250000000) := imul_px (-95529/625000000) (1056781/250000000) hp15 hs15 (by norm_num)
  have hS15 : (391326577/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (434481059/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1213466281/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-544935153/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp369 rp370 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt317.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt317.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt317.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt317.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (356630101/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (369258299/2500000000) := imul_nn (356630101/2500000000) (369258299/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (915640733/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (939315427/5000000000) := imul_nn (915640733/5000000000) (939315427/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (373978339/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3649438491/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (123563037/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1333695701/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp371 rp372 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt320.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt320.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt320.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt320.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-432624869/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-385551123/10000000000) := imul_px (-432624869/10000000000) (-385551123/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (69651269/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (452307821/2000000000) := imul_nn (69651269/312500000) (452307821/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2559201843/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (407985921/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2846655793/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1797617403/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp373 rp374 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt323.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt323.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt323.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt323.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1857216177/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-906235517/5000000000) := imul_px (-1857216177/10000000000) (-906235517/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (152053399/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1265894149/10000000000) := imul_nn (152053399/1250000000) (1265894149/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (350992833/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (725708167/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (812616597/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (972225791/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp375 rp376 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt326.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt326.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt326.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt326.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-428443653/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-422209521/2000000000) := imul_px (-428443653/2000000000) (-422209521/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-181038759/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-158371931/5000000000) := imul_px (-181038759/5000000000) (-158371931/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1440232599/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-659631271/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3701005467/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4544385093/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp377 rp378 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170897539009485638689/4096000000000000000) := imul_nn (8540832711899742699/204800000000000000) (170897539009485638689/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4219629/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8221/2048) (10477/1048576) (by norm_num) hx20
  have hc20r : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6351764969/10000000000) := cos_encl2 _ (8221/2048) (isub (-1301030857/2000000000) (-6351764969/10000000000) (imul_py (-257144803/400000000) (-6428299179/10000000000) pt329.1 hd20.1 (by norm_num)) (imul_nx (-7653421/1000000000) (7653421/1000000000) pt329.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595205251/10000000000) := sin_encl2 _ (8221/2048) (iadd (-3862026297/5000000000) (-7595205251/10000000000) (imul_py (-7659820099/10000000000) (-3829718873/5000000000) pt329.2 hd20.1 (by norm_num)) (imul_nx (-12846499/2000000000) (12846499/2000000000) pt329.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6351764969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595205251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-171491313/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-264798897/2000000000) := imul_px (-171491313/1250000000) (-264798897/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1628994933/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1583183559/10000000000) := imul_px (-1628994933/10000000000) (-1583183559/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2812163103/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-495906439/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1036005267/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1480600767/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp379 rp380 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1085505446905370519/25600000000000000) := imul_nn (8679933469946793331/204800000000000000) (1085505446905370519/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (613845/131072) (616491/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2403/512) (1323/131072) (by norm_num) hx21
  have hc21r : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89356259/10000000000) := cos_encl2 _ (2403/512) (isub (-18200199/625000000) (-89356259/10000000000) (imul_py (-190284569/10000000000) (-95137437/5000000000) pt332.1 hd21.1 (by norm_num)) (imul_nx (-20183723/2000000000) (20183723/2000000000) pt332.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999575943/1000000000) := sin_encl2 _ (2403/512) (iadd (-100001101/100000000) (-999575943/1000000000) (imul_py (-4999094713/5000000000) (-1249710013/1250000000) pt332.2 hd21.1 (by norm_num)) (imul_nx (-960337/5000000000) (960337/5000000000) pt332.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-89356259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-999575943/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-59877301/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-907811/500000000) := imul_px (-59877301/10000000000) (-907811/500000000) hp21 hc21 (by norm_num)
  have hi21 : (-514056531/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-507757427/2500000000) := imul_px (-514056531/2500000000) (-507757427/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-718010101/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-250222747/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1578441/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (465085913/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp381 rp382 h1 h2
  have hx22r : (8812562034521870423/204800000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176334698836783024011/4096000000000000000) := imul_nn (8812562034521870423/204800000000000000) (176334698836783024011/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5589929/1048576) (5611607/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10939/2048) (10839/1048576) (by norm_num) hx22
  have hc22r : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5966304869/10000000000) := cos_encl2 _ (10939/2048) (isub (5798809487/10000000000) (5966304869/10000000000) (imul_nn (2941200017/5000000000) (2941357161/5000000000) pt335.1 hd22.1 (by norm_num)) (imul_nx (-83590547/10000000000) (83590547/10000000000) pt335.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4012697243/5000000000) := sin_encl2 _ (10939/2048) (iadd (-1018430537/1250000000) (-4012697243/5000000000) (imul_py (-505414713/625000000) (-4043101687/5000000000) pt335.2 hd22.1 (by norm_num)) (imul_px (-7601111/1250000000) (7601111/1250000000) pt335.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5966304869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4012697243/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1149910857/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (149687397/1250000000) := imul_nn (1149910857/10000000000) (149687397/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-51102389/312500000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-63657813/400000000) := imul_px (-51102389/312500000) (-63657813/400000000) hp22 hs22 (by norm_num)
  have hS22 : (-1722129547/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2010707/25000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-809746019/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-661273499/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (383291021/10000000000) (827429431/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-2819432443/1250000000) (-4602760609/5000000000) hT hI22 (by norm_num)
  have e3 := icmul (12649019427/5000000000) (1646561367/625000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (3125870331/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (3593378017/2000000000) := iadd (3125870331/10000000000) (3593378017/2000000000) (iadd (-22172168523/10000000000) (-8378091787/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-23984942449/10000000000) (-11196339173/10000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (315138151/10000000000) (194528829/2500000000) hM hI22 (by norm_num)
  have f3 := icmul (-562126279/156250000) (-700235943/200000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (2049747877/2000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (6116151133/2500000000) := isub (2049747877/2000000000) (6116151133/2500000000) (isub (-4952611553/2000000000) (-2877869331/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-575360933/10000000000) (-68500549/1250000000) hM hr22 (by norm_num)
  have u2 := imul_px (-22775296761/10000000000) (-11077174369/5000000000) hT hi22 (by norm_num)
  have hY := iadd (-11675328847/5000000000) (-2270235313/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4001948063/2500000000) (13029811/7812500) hT hr22 (by norm_num)
  have v2 := imul_nx (379211581/5000000000) (785699231/10000000000) hM hi22 (by norm_num)
  have hYI := isub (15222093021/10000000000) (7959867459/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1942264795901/10000000000) (-242548753023/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (679731369/1250000000) (816063881/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-232586049267/10000000000) (-111563777781/5000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-266898009/2500000000) (-865404247/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-233653641303/10000000000) (-223992959809/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (9770381/156250000) (781788661/10000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (154401231633/5000000000) (79403496913/2500000000) hw hi22 (by norm_num)
  have hZI := isub (-79247170817/2500000000) (-61604134921/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1698999403/1250000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (28793760751/10000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (34004913/312500000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (15686813043/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1698999403/1250000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (34004913/312500000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (133/256) (67/128) (57047/4096) (3367361/16777216) (1698999403/1250000000) (34004913/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp276 rp277 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt383.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt383.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt383.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt383.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6812276619/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3393023439/5000000000) := imul_px (-6812276619/10000000000) (-3393023439/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1621146147/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1583719563/10000000000) := imul_px (-1621146147/10000000000) (-1583719563/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3187723381/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1606976561/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1621146147/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1583719563/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp279 rp280 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt384.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt384.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt384.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt384.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1307058323/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1037841239/2000000000) := imul_px (-1307058323/2500000000) (-1037841239/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1099167963/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2246875143/10000000000) := imul_nn (1099167963/5000000000) (2246875143/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2040509911/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1975253073/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (577189779/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (33157779/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp282 rp283 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt385.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt385.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt385.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt385.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (434493907/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2194737761/5000000000) := imul_nn (434493907/1000000000) (2194737761/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (430009199/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (137728687/625000000) := imul_nn (430009199/2000000000) (137728687/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2304429159/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2414222449/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1363617887/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (716703643/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp285 rp286 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt386.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt386.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt386.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt386.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-397446271/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3929934073/10000000000) := imul_px (-397446271/1000000000) (-3929934073/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-459569487/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-892023449/5000000000) := imul_px (-459569487/2500000000) (-892023449/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1670033551/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-189463953/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (444478913/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (541383837/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp288 rp289 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt387.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt387.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt387.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt387.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (969866323/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (783027777/2000000000) := imul_nn (969866323/2500000000) (783027777/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-704773347/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-5217713/80000000) := imul_px (-704773347/10000000000) (-5217713/80000000) hp6 hs6 (by norm_num)
  have hS6 : (2209431741/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2399427261/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (184184479/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (430553549/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp291 rp292 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt388.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt388.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt388.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt388.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-91542209/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1409135401/10000000000) := imul_px (-91542209/625000000) (-1409135401/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1667876599/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (169021603/500000000) := imul_nn (1667876599/5000000000) (169021603/500000000) hp7 hs7 (by norm_num)
  have hS7 : (744756397/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (49514593/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3519937677/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3810985609/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp294 rp295 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt389.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt389.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt389.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt389.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1323165047/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-518957901/2000000000) := imul_px (-1323165047/5000000000) (-518957901/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2206936823/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2152883713/10000000000) := imul_px (-2206936823/10000000000) (-2152883713/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1901573697/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-320899529/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (656500427/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (207262737/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp297 rp298 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt390.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt390.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt390.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt390.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1096132869/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (89841199/400000000) := imul_nn (1096132869/5000000000) (89841199/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-585494137/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2288824047/10000000000) := imul_px (-585494137/2500000000) (-2288824047/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (290692041/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (64153233/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-514487847/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-630722151/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp300 rp301 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt391.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt391.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt391.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt391.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (74112543/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1211221611/5000000000) := imul_nn (74112543/312500000) (1211221611/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (183754143/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (945958189/5000000000) := imul_nn (183754143/1000000000) (945958189/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2662293417/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (23937309/78125000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (101070717/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1261194227/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp303 rp304 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt392.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt392.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt392.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt392.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1200187019/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1146694439/10000000000) := imul_px (-1200187019/10000000000) (-1146694439/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1310001457/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2663695911/10000000000) := imul_nn (1310001457/5000000000) (2663695911/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (731053199/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1917281113/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (68571373/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1962445069/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp306 rp307 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt393.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt393.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt393.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt393.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-346666331/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-548750193/2000000000) := imul_px (-346666331/1250000000) (-548750193/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-186969741/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-8727563/625000000) := imul_px (-186969741/10000000000) (-8727563/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-5244897/40000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-206617463/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3241598909/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (378524913/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp309 rp310 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt394.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt394.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt394.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt394.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1049948489/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-249468999/2500000000) := imul_px (-1049948489/10000000000) (-249468999/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2466644071/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-606140119/2500000000) := imul_px (-2466644071/10000000000) (-606140119/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2361172739/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-228043231/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (387477419/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (680344327/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp312 rp313 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt395.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt395.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt395.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt395.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1489246399/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (770482663/5000000000) := imul_nn (1489246399/10000000000) (770482663/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1038471901/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2029101847/10000000000) := imul_px (-1038471901/5000000000) (-2029101847/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-43596317/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-141690261/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-325497241/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-668413193/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp315 rp316 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt396.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt396.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt396.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt396.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2447426961/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (38668023/156250000) := imul_nn (2447426961/10000000000) (38668023/156250000) hp15 hc15 (by norm_num)
  have hi15 : (42184107/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (21966969/2500000000) := imul_nn (42184107/10000000000) (21966969/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1575500621/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (43827459/200000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1259804857/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-580545317/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp318 rp319 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt397.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt397.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt397.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt397.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (140724447/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1457844107/10000000000) := imul_nn (140724447/1000000000) (1457844107/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (939264263/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (481396981/2500000000) := imul_nn (939264263/5000000000) (481396981/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2982745091/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3649217057/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (618723669/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1345042607/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp321 rp322 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt398.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt398.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt398.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt398.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-120252803/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-54072159/1250000000) := imul_px (-120252803/2500000000) (-54072159/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (2244945023/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (569709469/2500000000) := imul_nn (2244945023/10000000000) (569709469/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2501733879/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (643327957/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (715917173/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3623880483/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp324 rp325 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt399.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt399.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt399.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt399.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-950834677/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1856809477/10000000000) := imul_px (-950834677/5000000000) (-1856809477/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (298658347/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1244752779/10000000000) := imul_nn (298658347/2500000000) (1244752779/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (24002581/400000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (339957577/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (6341097/15625000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2434316631/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp327 rp328 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt400.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt400.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt400.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt400.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1080141757/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-425592311/2000000000) := imul_px (-1080141757/5000000000) (-425592311/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-8170773/200000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-72406333/2000000000) := imul_px (-8170773/200000000) (-72406333/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1560218989/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-768131247/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (364976343/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4506601597/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp330 rp331 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt401.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt401.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt401.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt401.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1356148551/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-653761711/5000000000) := imul_px (-1356148551/10000000000) (-653761711/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-104644777/625000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1628316061/10000000000) := imul_px (-104644777/625000000) (-1628316061/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-145818377/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2075654669/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (987723499/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (89946423/312500000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp333 rp334 h1 h2
  have hx21r : (173680871504754373607/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (173680871504754373607/4096000000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1232925/262144) (1238243/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9653/2048) (2659/262144) (by norm_num) hx21
  have hc21r : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (111332009/10000000000) := cos_encl2 _ (9653/2048) (isub (-22883501/2500000000) (111332009/10000000000) (imul_nn (9898747/10000000000) (4949629/5000000000) pt402.1 hd21.1 (by norm_num)) (imul_nx (-101432751/10000000000) (101432751/10000000000) pt402.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999690129/5000000000) := sin_encl2 _ (9653/2048) (iadd (-1250011939/1250000000) (-4999690129/5000000000) (imul_py (-9999995101/10000000000) (-9999480669/10000000000) pt402.2 hd21.1 (by norm_num)) (imul_px (-100411/10000000000) (100411/10000000000) pt402.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (111332009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4999690129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-19046423/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (23165997/10000000000) := imul_px (-19046423/10000000000) (23165997/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-260102849/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-128504567/625000000) := imul_px (-260102849/1250000000) (-128504567/625000000) hp21 hs21 (by norm_num)
  have hS21 : (-2935413963/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-64140271/312500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-52687897/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (51388279/625000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp336 rp337 h1 h2
  have hx22r : (176334698836678057531/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88209078491511861381/2048000000000000000) := imul_nn (176334698836678057531/4096000000000000000) (88209078491511861381/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5610847/1048576) (5632673/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (2745/512) (10913/1048576) (by norm_num) hx22
  have hc22r : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6126334133/10000000000) := cos_encl2 _ (2745/512) (isub (5960169281/10000000000) (6126334133/10000000000) (imul_nn (3021544029/5000000000) (1510853839/2500000000) pt403.1 hd22.1 (by norm_num)) (imul_nx (-82918777/10000000000) (82918777/10000000000) pt403.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-197598141/250000000) := sin_encl2 _ (2745/512) (iadd (-2007537547/2500000000) (-197598141/250000000) (imul_py (-3983626829/5000000000) (-796682217/1000000000) pt403.2 hd22.1 (by norm_num)) (imul_px (-6289653/1000000000) (6289653/1000000000) pt403.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6126334133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-197598141/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1196265923/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (622277747/5000000000) := imul_nn (1196265923/10000000000) (622277747/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1631312839/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-12691179/80000000) := imul_px (-1631312839/10000000000) (-12691179/80000000) hp22 hs22 (by norm_num)
  have hS22 : (-43478701/250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-403966589/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1736688633/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-764184911/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp339 rp340 h1 h2
  have hx23r : (89435269268028183841/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89477598439995751239/2048000000000000000) := imul_nn (89435269268028183841/2048000000000000000) (89477598439995751239/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6260469/1048576) (6282507/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12249/2048) (11019/1048576) (by norm_num) hx23
  have hc23r : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9578034649/10000000000) := cos_encl2 _ (12249/2048) (isub (594684411/625000000) (9578034649/10000000000) (imul_nn (9546229051/10000000000) (4773378087/5000000000) pt404.1 hd23.1 (by norm_num)) (imul_nx (-1251139/400000000) (1251139/400000000) pt404.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-575199091/2000000000) := sin_encl2 _ (12249/2048) (iadd (-307680469/1000000000) (-575199091/2000000000) (imul_py (-1488241123/5000000000) (-2976317899/10000000000) pt404.2 hd23.1 (by norm_num)) (imul_px (-25080611/2500000000) (25080611/2500000000) pt404.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9578034649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-575199091/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1866147761/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1901672973/10000000000) := imul_nn (1866147761/10000000000) (1901672973/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-610884857/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-70507887/1250000000) := imul_px (-610884857/10000000000) (-70507887/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (126999721/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (218747959/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-234757349/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1328248007/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp406 rp407 h1 h2
  have hx24r : (181298436859805366047/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90692122156664932691/2048000000000000000) := imul_nn (181298436859805366047/4096000000000000000) (90692122156664932691/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (293613/1048576) (315667/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (595/2048) (11027/1048576) (by norm_num) hx24
  have hc24r : (596892209/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4805526911/5000000000) := cos_encl2 _ (595/2048) (isub (596892209/625000000) (4805526911/5000000000) (imul_nn (4790199847/5000000000) (149702023/156250000) pt405.1 hd24.1 (by norm_num)) (imul_px (-602487/200000000) (602487/200000000) pt405.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2763662043/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (593065949/2000000000) := sin_encl2 _ (595/2048) (iadd (2763662043/10000000000) (593065949/2000000000) (imul_nn (572883339/2000000000) (2864575093/10000000000) pt405.2 hd24.1 (by norm_num)) (imul_px (-25188663/2500000000) (25188663/2500000000) pt405.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (596892209/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4805526911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2763662043/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (593065949/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (916057539/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (933404513/5000000000) := imul_nn (916057539/5000000000) (933404513/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (265089053/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (575972671/10000000000) := imul_nn (265089053/5000000000) (575972671/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1959114799/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (2960548821/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-227174423/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-94034417/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-358503959/2500000000) (-470646719/5000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-6330934091/2500000000) (-2095461479/2000000000) hT hI24 (by norm_num)
  have e3 := icmul (2748172617/625000000) (2800213539/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (2151626209/1250000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (33384815791/10000000000) := iadd (2151626209/1250000000) (33384815791/10000000000) (iadd (-133788761/50000000) (-11418600833/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (27285552231/10000000000) (4125253013/1000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (36144479/1000000000) (88030089/1000000000) hM hI24 (by norm_num)
  have f3 := icmul (795267159/625000000) (1727918013/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (12581907237/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (7041702699/2500000000) := isub (12581907237/10000000000) (7041702699/2500000000) (isub (26405251341/10000000000) (2044554267/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-452117811/5000000000) (-880274041/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (7384050393/10000000000) (4012825223/5000000000) hT hi24 (by norm_num)
  have hY := iadd (6479814771/10000000000) (1429075281/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25516764857/10000000000) (5202454021/2000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-278986763/10000000000) (-254734011/10000000000) hM hi24 (by norm_num)
  have hYI := isub (6442874717/2500000000) (6572814217/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-194410290003/1000000000) (-971113629639/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2176170349/5000000000) (2721500397/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-2903415073/80000000) (-177919192331/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (115375787/5000000000) (313501971/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-362696132551/10000000000) (-355524882691/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (797398901/10000000000) (508052151/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-111975014003/10000000000) (-51486318487/5000000000) hw hi24 (by norm_num)
  have hZI := isub (830160287/80000000) (22598223661/2000000000) g3 g4 (by norm_num)
  have hPR2 : (12380959897/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (903451469/312500000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-203408573/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (7836695817/5000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12380959897/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 24 σ t (33/64) (133/256) (28537/2048) (3258733/16777216) (12380959897/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp341 rp342 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt383.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt383.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt383.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt383.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1358771219/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1691924491/2500000000) := imul_px (-1358771219/2000000000) (-1691924491/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-808381269/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-394859329/2500000000) := imul_px (-808381269/5000000000) (-394859329/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (641228781/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (808075509/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-808381269/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-394859329/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp343 rp344 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt384.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt384.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt384.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt384.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1301461083/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-645873139/1250000000) := imul_px (-1301461083/2500000000) (-645873139/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2188922269/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (559313327/2500000000) := imul_nn (2188922269/10000000000) (559313327/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1999700427/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-483670769/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (572159731/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (82226999/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp345 rp346 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt385.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt385.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt385.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt385.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4321473961/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4365769597/10000000000) := imul_nn (4321473961/10000000000) (4365769597/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (106921727/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2191757849/10000000000) := imul_nn (106921727/500000000) (2191757849/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1160886767/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2431086521/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2710594271/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2849573841/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp347 rp348 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt386.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt386.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt386.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt386.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1974776993/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-122040773/312500000) := imul_px (-1974776993/5000000000) (-122040773/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-913378553/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-443216519/2500000000) := imul_px (-913378553/5000000000) (-443216519/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-406945113/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-294843643/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (176767433/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (215341553/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp349 rp350 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt387.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt387.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt387.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt387.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1926203511/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3887832403/10000000000) := imul_nn (1926203511/5000000000) (3887832403/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-699857843/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-647665099/10000000000) := imul_px (-699857843/10000000000) (-647665099/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (222462657/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (603403547/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (91989661/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (214521333/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp351 rp352 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt388.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt388.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt388.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt388.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1453584249/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-13984647/100000000) := imul_px (-1453584249/10000000000) (-13984647/100000000) hp7 hc7 (by norm_num)
  have hi7 : (3310493153/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (670966821/2000000000) := imul_nn (3310493153/10000000000) (670966821/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (771042321/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (63446843/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (139778899/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3783876771/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp353 rp354 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt389.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt389.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt389.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt389.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1312460619/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2573798139/10000000000) := imul_px (-1312460619/5000000000) (-2573798139/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1094541333/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2135467283/10000000000) := imul_px (-1094541333/5000000000) (-2135467283/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1853878917/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1558648651/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1305389809/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (103025593/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp355 rp356 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt390.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt390.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt390.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt390.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (8694121/40000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2226834889/10000000000) := imul_nn (8694121/40000000) (2226834889/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-58049037/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-453852671/2000000000) := imul_px (-58049037/250000000) (-453852671/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (319651333/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (334093119/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1016571671/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-620853867/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp357 rp358 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt391.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt391.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt391.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt391.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (587591473/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (480150441/2000000000) := imul_nn (587591473/2500000000) (480150441/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (455271989/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1874975799/10000000000) := imul_nn (455271989/2500000000) (1874975799/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (106800689/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3068938443/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (160903257/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (313530483/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp359 rp360 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt392.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt392.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt392.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt392.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-148624689/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1136003753/10000000000) := imul_px (-148624689/1250000000) (-1136003753/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (324447063/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2638861911/10000000000) := imul_nn (324447063/1250000000) (2638861911/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1481019713/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (193293469/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3400092789/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3892983843/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp361 rp362 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt393.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt393.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt393.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt393.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-54930821/200000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2717247243/10000000000) := imul_px (-54930821/200000000) (-2717247243/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-92581833/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-69146061/5000000000) := imul_px (-92581833/5000000000) (-69146061/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1265521337/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-784312553/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3214929123/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3754691721/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp363 rp364 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt394.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt394.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt394.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt394.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-129935167/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-987927889/10000000000) := imul_px (-129935167/1250000000) (-987927889/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-610513397/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-600097337/2500000000) := imul_px (-610513397/2500000000) (-600097337/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2305002673/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-886120221/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (154575107/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1354302373/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp365 rp366 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt395.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt395.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt395.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt395.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (18424661/125000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (762580627/5000000000) := imul_nn (18424661/125000000) (762580627/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2055642757/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2008291641/10000000000) := imul_px (-2055642757/10000000000) (-2008291641/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-831029793/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-61769797/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-641383611/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-163497317/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp367 rp368 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt396.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt396.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt396.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt396.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2421673733/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (489742519/2000000000) := imul_nn (2421673733/10000000000) (489742519/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (20870111/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (21735819/2500000000) := imul_nn (20870111/5000000000) (21735819/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (79532197/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2201633407/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1241027/10000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-70880749/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp369 rp370 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt397.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt397.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt397.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt397.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (174010723/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (288428009/2000000000) := imul_nn (174010723/1250000000) (288428009/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1858293219/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (238105659/1250000000) := imul_nn (1858293219/10000000000) (238105659/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (745682431/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (910943363/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (617266219/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16722491/125000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp371 rp372 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt398.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt398.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt398.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt398.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-237858597/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-213908069/5000000000) := imul_px (-237858597/5000000000) (-213908069/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1110118089/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (140859809/625000000) := imul_nn (1110118089/5000000000) (140859809/625000000) hp17 hs17 (by norm_num)
  have hS17 : (250701253/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1607978657/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2837502397/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (28059033/78125000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp373 rp374 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt399.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt399.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt399.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt399.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1880319293/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1835962817/10000000000) := imul_px (-1880319293/10000000000) (-1835962817/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1181221071/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1230777927/10000000000) := imul_nn (1181221071/10000000000) (1230777927/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (626693237/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1379994497/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1004680867/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4822334151/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp375 rp376 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt400.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt400.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt400.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt400.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2135578813/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2103626609/10000000000) := imul_px (-2135578813/10000000000) (-2103626609/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-403866659/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-357891543/10000000000) := imul_px (-403866659/10000000000) (-357891543/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-188610697/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-45227007/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3614856809/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (279027663/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp377 rp378 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt401.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt401.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt401.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt401.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1340371157/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-32307797/250000000) := imul_px (-1340371157/10000000000) (-32307797/250000000) hp20 hc20 (by norm_num)
  have hi20 : (-1654837483/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-804686231/5000000000) := imul_px (-1654837483/10000000000) (-804686231/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2849256733/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-251992999/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (980009663/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1427535073/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp379 rp380 h1 h2
  have hx21r : (173680871504754373607/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (173680871504754373607/4096000000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1232925/262144) (1238243/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9653/2048) (2659/262144) (by norm_num) hx21
  have hc21r : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (111332009/10000000000) := cos_encl2 _ (9653/2048) (isub (-22883501/2500000000) (111332009/10000000000) (imul_nn (9898747/10000000000) (4949629/5000000000) pt402.1 hd21.1 (by norm_num)) (imul_nx (-101432751/10000000000) (101432751/10000000000) pt402.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999690129/5000000000) := sin_encl2 _ (9653/2048) (iadd (-1250011939/1250000000) (-4999690129/5000000000) (imul_py (-9999995101/10000000000) (-9999480669/10000000000) pt402.2 hd21.1 (by norm_num)) (imul_px (-100411/10000000000) (100411/10000000000) pt402.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (111332009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4999690129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-9410627/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (22892127/10000000000) := imul_px (-9410627/5000000000) (22892127/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-514055781/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2031765421/10000000000) := imul_px (-514055781/2500000000) (-2031765421/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2868077987/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-398610373/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-48101899/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (32932189/400000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp381 rp382 h1 h2
  have hx22r : (176334698836678057531/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88209078491511861381/2048000000000000000) := imul_nn (176334698836678057531/4096000000000000000) (88209078491511861381/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5610847/1048576) (5632673/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (2745/512) (10913/1048576) (by norm_num) hx22
  have hc22r : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6126334133/10000000000) := cos_encl2 _ (2745/512) (isub (5960169281/10000000000) (6126334133/10000000000) (imul_nn (3021544029/5000000000) (1510853839/2500000000) pt403.1 hd22.1 (by norm_num)) (imul_nx (-82918777/10000000000) (82918777/10000000000) pt403.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-197598141/250000000) := sin_encl2 _ (2745/512) (iadd (-2007537547/2500000000) (-197598141/250000000) (imul_py (-3983626829/5000000000) (-796682217/1000000000) pt403.2 hd22.1 (by norm_num)) (imul_px (-6289653/1000000000) (6289653/1000000000) pt403.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6126334133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-197598141/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1181908697/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1229618707/10000000000) := imul_nn (1181908697/10000000000) (1229618707/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-322346861/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-391839477/2500000000) := imul_px (-322346861/2000000000) (-391839477/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-168616929/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-381716579/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1707938103/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-744053183/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp408 rp409 h1 h2
  have hx23r : (89435269268028183841/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89477598439995751239/2048000000000000000) := imul_nn (89435269268028183841/2048000000000000000) (89477598439995751239/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6260469/1048576) (6282507/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12249/2048) (11019/1048576) (by norm_num) hx23
  have hc23r : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9578034649/10000000000) := cos_encl2 _ (12249/2048) (isub (594684411/625000000) (9578034649/10000000000) (imul_nn (9546229051/10000000000) (4773378087/5000000000) pt404.1 hd23.1 (by norm_num)) (imul_nx (-1251139/400000000) (1251139/400000000) pt404.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-575199091/2000000000) := sin_encl2 _ (12249/2048) (iadd (-307680469/1000000000) (-575199091/2000000000) (imul_py (-1488241123/5000000000) (-2976317899/10000000000) pt404.2 hd23.1 (by norm_num)) (imul_px (-25080611/2500000000) (25080611/2500000000) pt404.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9578034649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-575199091/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (28803603/156250000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1878523167/10000000000) := imul_nn (28803603/156250000) (1878523167/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-603448317/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-139299147/2500000000) := imul_px (-603448317/10000000000) (-139299147/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (78630651/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1115090009/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-115569321/500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1301249771/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp410 rp411 h1 h2
  have hx24r : (181298436859805366047/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90692122156664932691/2048000000000000000) := imul_nn (181298436859805366047/4096000000000000000) (90692122156664932691/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (293613/1048576) (315667/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (595/2048) (11027/1048576) (by norm_num) hx24
  have hc24r : (596892209/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4805526911/5000000000) := cos_encl2 _ (595/2048) (isub (596892209/625000000) (4805526911/5000000000) (imul_nn (4790199847/5000000000) (149702023/156250000) pt405.1 hd24.1 (by norm_num)) (imul_px (-602487/200000000) (602487/200000000) pt405.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2763662043/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (593065949/2000000000) := sin_encl2 _ (595/2048) (iadd (2763662043/10000000000) (593065949/2000000000) (imul_nn (572883339/2000000000) (2864575093/10000000000) pt405.2 hd24.1 (by norm_num)) (imul_px (-25188663/2500000000) (25188663/2500000000) pt405.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (596892209/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4805526911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2763662043/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (593065949/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (226188887/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (230472203/1250000000) := imul_nn (226188887/1250000000) (230472203/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (261818479/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (568866717/10000000000) := imul_nn (261818479/5000000000) (568866717/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (983386199/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (2958867633/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-893874731/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-366191527/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-710821717/5000000000) (-93728997/1000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-4982129531/2000000000) (-1275032229/1250000000) hT hI24 (by norm_num)
  have e3 := icmul (678566661/156250000) (691416609/156250000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (3419195043/2000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (16556557587/5000000000) := iadd (3419195043/2000000000) (16556557587/5000000000) (iadd (-26332291089/10000000000) (-5568773901/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13696101683/5000000000) (20614552159/5000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (349026299/10000000000) (3435831/40000000) hM hI24 (by norm_num)
  have f3 := icmul (785455437/625000000) (1706600151/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (1610055551/1250000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (28312791027/10000000000) := isub (1610055551/1250000000) (28312791027/10000000000) (isub (1658327851/625000000) (40880078019/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-885877531/10000000000) (-862345131/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (3646474309/5000000000) (15853271/20000000) hT hi24 (by norm_num)
  have hY := iadd (6407071087/10000000000) (7064290369/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12600974059/5000000000) (25691348661/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-273322681/10000000000) (-249545737/10000000000) hM hi24 (by norm_num)
  have hYI := isub (5090298771/2000000000) (12982335671/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1944101374151/10000000000) (-1942225733399/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (340026617/625000000) (6531600953/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-71689812249/2000000000) (-21965493847/625000000) hw hr24 (by norm_num)
  have g2 := imul_nn (56976161/2000000000) (4644513/125000000) hwi hi24 (by norm_num)
  have hZ := iadd (-8954104511/250000000) (-10971135641/312500000) g1 g2 (by norm_num)
  have g3 := imul_nn (492225549/5000000000) (1204281969/10000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-110593456623/10000000000) (-50851058739/5000000000) hw hi24 (by norm_num)
  have hZI := isub (802238817/78125000) (3493679331/312500000) g3 g4 (by norm_num)
  have hPR2 : (12320204403/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (358632057/125000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (127329661/5000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (15975230693/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12320204403/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (127329661/5000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (133/256) (67/128) (28537/2048) (3218529/16777216) (12320204403/10000000000) (127329661/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

end RB2_H_c39
end EM

#print axioms EM.RB2_H_c39.tile0
#print axioms EM.RB2_H_c39.tile1
#print axioms EM.RB2_H_c39.tile2
#print axioms EM.RB2_H_c39.tile3
#print axioms EM.RB2_H_c39.tile4
#print axioms EM.RB2_H_c39.tile5
#print axioms EM.RB2_H_c39.tile6
#print axioms EM.RB2_H_c39.tile7
#print axioms EM.RB2_H_c39.tile8
#print axioms EM.RB2_H_c39.tile9
