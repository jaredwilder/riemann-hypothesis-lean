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
namespace RB2_H_c4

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

theorem pt0 : ((-73208333/80000000) ≤ Real.cos (349/128) ∧ Real.cos (349/128) ≤ (-1143880203/1250000000)) ∧ ((2016087621/5000000000) ≤ Real.sin (349/128) ∧ Real.sin (349/128) ≤ (4032175243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-71049979/500000000) ≤ Real.cos (3509/2048) ∧ Real.cos (3509/2048) ≤ (-1420999579/10000000000)) ∧ ((2474630783/2500000000) ≤ Real.sin (3509/2048) ∧ Real.sin (3509/2048) ≤ (9898523133/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((6744708379/10000000000) ≤ Real.cos (11167/2048) ∧ Real.cos (11167/2048) ≤ (337235419/500000000)) ∧ ((-7383014891/10000000000) ≤ Real.sin (11167/2048) ∧ Real.sin (11167/2048) ≤ (-738301489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-598215259/1250000000) ≤ Real.cos (4239/2048) ∧ Real.cos (4239/2048) ≤ (-4785722071/10000000000)) ∧ ((1756096401/2000000000) ≤ Real.sin (4239/2048) ∧ Real.sin (4239/2048) ≤ (4390241003/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1345447681/5000000000) ≤ Real.cos (9093/2048) ∧ Real.cos (9093/2048) ≤ (-2690895361/10000000000)) ∧ ((-9631151653/10000000000) ≤ Real.sin (9093/2048) ∧ Real.sin (9093/2048) ≤ (-2407787913/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((4936011889/5000000000) ≤ Real.cos (41/256) ∧ Real.cos (41/256) ≤ (9872023779/10000000000)) ∧ ((1594724589/10000000000) ≤ Real.sin (41/256) ∧ Real.sin (41/256) ≤ (159472459/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-292430019/312500000) ≤ Real.cos (89/32) ∧ Real.cos (89/32) ≤ (-9357760607/10000000000)) ∧ ((3525949009/10000000000) ≤ Real.sin (89/32) ∧ Real.sin (89/32) ≤ (352594901/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-2274873919/10000000000) ≤ Real.cos (3687/2048) ∧ Real.cos (3687/2048) ≤ (-1137436959/5000000000)) ∧ ((9737810259/10000000000) ≤ Real.sin (3687/2048) ∧ Real.sin (3687/2048) ≤ (486890513/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1502707343/2000000000) ≤ Real.cos (89/16) ∧ Real.cos (89/16) ≤ (1878384179/2500000000)) ∧ ((-131979947/200000000) ≤ Real.sin (89/16) ∧ Real.sin (89/16) ≤ (-6598997349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-5862881877/10000000000) ≤ Real.cos (1125/512) ∧ Real.cos (1125/512) ≤ (-1465720469/2500000000)) ∧ ((405051281/500000000) ≤ Real.sin (1125/512) ∧ Real.sin (1125/512) ≤ (8101025621/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1304729691/10000000000) ≤ Real.cos (9383/2048) ∧ Real.cos (9383/2048) ≤ (-130472969/1000000000)) ∧ ((-9914518669/10000000000) ≤ Real.sin (9383/2048) ∧ Real.sin (9383/2048) ≤ (-2478629667/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((2377414169/2500000000) ≤ Real.cos (161/512) ∧ Real.cos (161/512) ≤ (9509656677/10000000000)) ∧ ((3092964581/10000000000) ≤ Real.sin (161/512) ∧ Real.sin (161/512) ≤ (1546482291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4704057741/10000000000) ≤ Real.cos (1055/512) ∧ Real.cos (1055/512) ≤ (-235202887/500000000)) ∧ ((1103062787/1250000000) ≤ Real.sin (1055/512) ∧ Real.sin (1055/512) ≤ (8824502297/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9480581691/10000000000) ≤ Real.cos (5771/2048) ∧ Real.cos (5771/2048) ≤ (-948058169/1000000000)) ∧ ((397621263/1250000000) ≤ Real.sin (5771/2048) ∧ Real.sin (5771/2048) ≤ (636194021/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-113461457/400000000) ≤ Real.cos (1903/1024) ∧ Real.cos (1903/1024) ≤ (-354567053/1250000000)) ∧ ((9589268017/10000000000) ≤ Real.sin (1903/1024) ∧ Real.sin (1903/1024) ≤ (4794634009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((3988142919/5000000000) ≤ Real.cos (5771/1024) ∧ Real.cos (5771/1024) ≤ (7976285839/10000000000)) ∧ ((-1507872347/2500000000) ≤ Real.sin (5771/1024) ∧ Real.sin (5771/1024) ≤ (-6031489387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-3264588701/5000000000) ≤ Real.cos (2337/1024) ∧ Real.cos (2337/1024) ≤ (-6529177401/10000000000)) ∧ ((7574288247/10000000000) ≤ Real.sin (2337/1024) ∧ Real.sin (2337/1024) ≤ (946786031/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-9027899/250000000) ≤ Real.cos (9577/2048) ∧ Real.cos (9577/2048) ≤ (-361115959/10000000000)) ∧ ((-9993477637/10000000000) ≤ Real.sin (9577/2048) ∧ Real.sin (9577/2048) ≤ (-2498369409/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((9143112751/10000000000) ≤ Real.cos (427/1024) ∧ Real.cos (427/1024) ≤ (571444547/625000000)) ∧ ((4050122123/10000000000) ≤ Real.sin (427/1024) ∧ Real.sin (427/1024) ≤ (1012530531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-2819602707/5000000000) ≤ Real.cos (1111/512) ∧ Real.cos (1111/512) ≤ (-5639205413/10000000000)) ∧ ((8258290519/10000000000) ≤ Real.sin (1111/512) ∧ Real.sin (1111/512) ≤ (206457263/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-8390812223/10000000000) ≤ Real.cos (1903/512) ∧ Real.cos (1903/512) ≤ (-4195406111/5000000000)) ∧ ((-1360015401/2500000000) ≤ Real.sin (1903/512) ∧ Real.sin (1903/512) ≤ (-5440061603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-588745703/625000000) ≤ Real.cos (5733/2048) ∧ Real.cos (5733/2048) ≤ (-9419931247/10000000000)) ∧ ((3356321691/10000000000) ≤ Real.sin (5733/2048) ∧ Real.sin (5733/2048) ≤ (839080423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-2554423803/10000000000) ≤ Real.cos (1873/1024) ∧ Real.cos (1873/1024) ≤ (-1277211901/5000000000)) ∧ ((966824281/1000000000) ≤ Real.sin (1873/1024) ∧ Real.sin (1873/1024) ≤ (9668242811/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((1937526887/2500000000) ≤ Real.cos (11467/2048) ∧ Real.cos (11467/2048) ≤ (7750107549/10000000000)) ∧ ((-6319480437/10000000000) ≤ Real.sin (11467/2048) ∧ Real.sin (11467/2048) ≤ (-1579870109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-3100812247/5000000000) ≤ Real.cos (4587/2048) ∧ Real.cos (4587/2048) ≤ (-6201624493/10000000000)) ∧ ((3922367067/5000000000) ≤ Real.sin (4587/2048) ∧ Real.sin (4587/2048) ≤ (1568946827/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-833857939/10000000000) ≤ Real.cos (1185/256) ∧ Real.cos (1185/256) ≤ (-416928969/5000000000)) ∧ ((-9965173403/10000000000) ≤ Real.sin (1185/256) ∧ Real.sin (1185/256) ≤ (-4982586701/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((1167331957/1250000000) ≤ Real.cos (749/2048) ∧ Real.cos (749/2048) ≤ (9338655657/10000000000)) ∧ ((715248503/2000000000) ≤ Real.sin (749/2048) ∧ Real.sin (749/2048) ≤ (894060629/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-4326886743/5000000000) ≤ Real.cos (5359/2048) ∧ Real.cos (5359/2048) ≤ (-1730754697/2000000000)) ∧ ((1252801971/2500000000) ≤ Real.sin (5359/2048) ∧ Real.sin (5359/2048) ≤ (1002241577/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((312404617/10000000000) ≤ Real.cos (3153/2048) ∧ Real.cos (3153/2048) ≤ (156202309/5000000000)) ∧ ((78086867/78125000) ≤ Real.sin (3153/2048) ∧ Real.sin (3153/2048) ≤ (9995118977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((4977559107/10000000000) ≤ Real.cos (5359/1024) ∧ Real.cos (5359/1024) ≤ (1244389777/2500000000)) ∧ ((-1734634317/2000000000) ≤ Real.sin (5359/1024) ∧ Real.sin (5359/1024) ≤ (-67759153/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-2422006181/10000000000) ≤ Real.cos (1859/1024) ∧ Real.cos (1859/1024) ≤ (-121100309/500000000)) ∧ ((606391369/625000000) ≤ Real.sin (1859/1024) ∧ Real.sin (1859/1024) ≤ (1940452381/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-2639554891/5000000000) ≤ Real.cos (133/32) ∧ Real.cos (133/32) ≤ (-5279109781/10000000000)) ∧ ((-8492997111/10000000000) ≤ Real.sin (133/32) ∧ Real.sin (133/32) ≤ (-849299711/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1657/128) ≤ t) (h4 : t ≤ (3341/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1657/128) ≤ t ∧ t ≤ (3341/256) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (574272439093143099/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1157902365126873197/128000000000000000) := imul_nn (574272439093143099/64000000000000000) (1157902365126873197/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2820481/1048576) (2897535/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (349/128) (38527/1048576) (by norm_num) hx2
  have hc2r : (-9299192657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2249178421/2500000000) := cos_encl2 _ (349/128) (isub (-9299192657/10000000000) (-2249178421/2500000000) (imul_py (-73208333/80000000) (-2286216179/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-18518879/1250000000) (18518879/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1846612023/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (218420237/500000000) := sin_encl2 _ (349/128) (iadd (1846612023/5000000000) (218420237/500000000) (imul_nn (4029453543/10000000000) (4032175243/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-336229497/10000000000) (336229497/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9299192657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2249178421/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1846612023/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (218420237/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-251869711/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1166729131/2000000000) := imul_px (-251869711/400000000) (-1166729131/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2394758927/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2957968719/10000000000) := imul_nn (2394758927/10000000000) (2957968719/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (148130289/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (833270869/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2394758927/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2957968719/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (910200281160756973/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3670463656443125659/256000000000000000) := imul_nn (910200281160756973/64000000000000000) (3670463656443125659/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (433947/262144) (464357/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (3509/2048) (15205/262144) (by norm_num) hx3
  have hc3r : (-1995138391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-422235221/5000000000) := cos_encl2 _ (3509/2048) (isub (-1995138391/10000000000) (-422235221/5000000000) (imul_py (-71049979/500000000) (-1418609253/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-574138811/10000000000) (574138811/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9799450907/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990472311/5000000000) := sin_encl2 _ (3509/2048) (iadd (9799450907/10000000000) (4990472311/5000000000) (imul_nn (2470468099/2500000000) (9898523133/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-82421489/10000000000) (82421489/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1995138391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-422235221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9799450907/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4990472311/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-268863883/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-424994701/10000000000) := imul_px (-268863883/2500000000) (-424994701/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1232936793/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5380109047/10000000000) := imul_nn (1232936793/2500000000) (5380109047/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2627801693/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (935339911/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7326506099/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4169038883/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1148544878187056703/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (231580473025226299/12800000000000000) := imul_nn (1148544878187056703/64000000000000000) (231580473025226299/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5640727/1048576) (5794281/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11167/2048) (76777/1048576) (by norm_num) hx4
  have hc4r : (1546510569/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7285294599/10000000000) := cos_encl2 _ (11167/2048) (isub (1546510569/2500000000) (7285294599/10000000000) (imul_nn (1345325699/2000000000) (337235419/500000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-540586219/10000000000) (540586219/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1575372829/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3434687353/5000000000) := sin_encl2 _ (11167/2048) (iadd (-1575372829/2000000000) (-3434687353/5000000000) (imul_py (-7383014891/10000000000) (-184080599/250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-246924627/5000000000) (246924627/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1546510569/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7285294599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1575372829/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3434687353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2600909503/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (208770213/625000000) := imul_nn (2600909503/10000000000) (208770213/625000000) hp4 hc4 (by norm_num)
  have hi4 : (-3611559331/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2888215301/10000000000) := imul_px (-3611559331/10000000000) (-2888215301/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1307177799/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1770420763/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (232184173/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1089972493/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2666838620901757719/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (537713206544530159/25600000000000000) := imul_nn (2666838620901757719/128000000000000000) (537713206544530159/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1040595/524288) (1129773/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4239/2048) (44589/524288) (by norm_num) hx5
  have hc5r : (-553247369/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2010831501/5000000000) := cos_encl2 _ (4239/2048) (isub (-553247369/1000000000) (-2010831501/5000000000) (imul_py (-598215259/1250000000) (-238420731/500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-373375809/5000000000) (373375809/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (8341717403/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4593746101/5000000000) := sin_encl2 _ (4239/2048) (iadd (8341717403/10000000000) (4593746101/5000000000) (imul_nn (8748727599/10000000000) (4390241003/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-101752549/2500000000) (101752549/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-553247369/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2010831501/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (8341717403/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4593746101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2237426953/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1470785229/10000000000) := imul_px (-2237426953/10000000000) (-1470785229/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3050696873/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3715578931/10000000000) := imul_nn (3050696873/10000000000) (3715578931/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2991284243/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5610897823/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6765643641/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2291360349/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (2968945440509339497/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1197253677338781049/51200000000000000) := imul_nn (2968945440509339497/128000000000000000) (1197253677338781049/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2278203/524288) (2377413/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (9093/2048) (49605/524288) (by norm_num) hx6
  have hc6r : (-225133589/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-17676091/100000000) := cos_encl2 _ (9093/2048) (isub (-225133589/625000000) (-17676091/100000000) (imul_py (-1345447681/5000000000) (-1339425581/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-455621031/5000000000) (455621031/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1977149621/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4666723529/5000000000) := sin_encl2 _ (9093/2048) (iadd (-1977149621/2000000000) (-4666723529/5000000000) (imul_py (-9631151653/10000000000) (-958804351/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-63649113/2500000000) (63649113/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-225133589/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-17676091/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1977149621/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4666723529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1314771821/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-57682157/1000000000) := imul_px (-1314771821/10000000000) (-57682157/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3608275173/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-761442899/2500000000) := imul_px (-3608275173/10000000000) (-761442899/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (838256211/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5034076253/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (789342117/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (30598349/50000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (3224373116983106003/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1625321451999194391/64000000000000000) := imul_nn (3224373116983106003/128000000000000000) (1625321451999194391/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60189/1048576) (275683/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (41/256) (107747/1048576) (by norm_num) hx7
  have hc7r : (96560391/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (627243161/625000000) := cos_encl2 _ (41/256) (isub (96560391/100000000) (627243161/625000000) (imul_nn (9819905897/10000000000) (9872023779/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-163866797/10000000000) (163866797/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (571900277/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (260912979/1000000000) := sin_encl2 _ (41/256) (iadd (571900277/10000000000) (260912979/1000000000) (imul_nn (1586305477/10000000000) (159472459/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-2536013/25000000) (2536013/25000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (96560391/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (627243161/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (571900277/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (260912979/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (715405903/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1679416801/5000000000) := imul_nn (715405903/2500000000) (1679416801/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (169485989/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (873229211/10000000000) := imul_nn (169485989/10000000000) (873229211/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2269068017/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1678581971/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3326854457/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6992899011/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1835949031/5000000000) (-425450253/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (43067170587/10000000000) (2851962353/312500000) hT hI7 (by norm_num)
  have e3 := icmul (5007841321/2500000000) (11755917607/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (59426637809/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (56536414749/5000000000) := iadd (59426637809/10000000000) (56536414749/5000000000) (iadd (1575810901/400000000) (22390248571/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (58747589127/10000000000) (109534030569/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1529696659/5000000000) (-1247570421/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (1186401923/10000000000) (6112604477/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (53882555071/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (27851755491/2500000000) := isub (53882555071/10000000000) (27851755491/2500000000) (isub (14998789887/2500000000) (112593423887/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1469489701/10000000000) (-536554427/5000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (2194049091/10000000000) (5698161707/5000000000) hT hi7 (by norm_num)
  have hY := iadd (72455939/1000000000) (64520091/62500000) u1 u2 (by norm_num)
  have v1 := imul_nn (18522305957/5000000000) (8767080519/2000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-19101889/500000000) (-12711449/2000000000) hM hi7 (by norm_num)
  have hYI := isub (37108169159/10000000000) (353739523/80000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-852981643677/5000000000) (-838960266113/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1657/1024) (3341/1024) hT h2s (by norm_num)
  have g1 := imul_py (-114600936267/2000000000) (-480157701407/10000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (34282017/1250000000) (1424540427/5000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-572730425199/10000000000) (-477308620553/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4630576489/10000000000) (10958850649/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-74484848771/5000000000) (-14219201043/5000000000) hw hi7 (by norm_num)
  have hZI := isub (1322759143/400000000) (159928548191/10000000000) g3 g4 (by norm_num)
  have hPR2 : (47446811181/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (107028304321/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (32167513199/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (94756848673/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (47446811181/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (32167513199/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (9/16) (5/8) (3341/256) (5615035/16777216) (47446811181/10000000000) (32167513199/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3341/256) ≤ t) (h4 : t ≤ (6709/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3341/256) ≤ t ∧ t ≤ (6709/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp19 rp20 h1 h2
  have hx2r : (1157902365123832887/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2325162217191317653/256000000000000000) := imul_nn (1157902365123832887/128000000000000000) (2325162217191317653/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1448569/524288) (1467783/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (89/32) (9607/524288) (by norm_num) hx2
  have hc2r : (-471118487/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9291580469/10000000000) := cos_encl2 _ (89/32) (isub (-471118487/500000000) (-9291580469/10000000000) (imul_py (-292430019/312500000) (-9356189601/10000000000) pt18.1 hd2.1 (by norm_num)) (imul_px (-16152283/2500000000) (16152283/2500000000) pt18.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3353886409/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (231088729/625000000) := sin_encl2 _ (89/32) (iadd (3353886409/10000000000) (231088729/625000000) (imul_nn (3525357063/10000000000) (352594901/1000000000) pt18.2 hd2.1 (by norm_num)) (imul_nx (-85735327/5000000000) (85735327/5000000000) pt18.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-471118487/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9291580469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3353886409/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (231088729/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6662623109/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-314579279/500000000) := imul_px (-6662623109/10000000000) (-314579279/500000000) hp2 hc2 (by norm_num)
  have hi2 : (2271009053/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1307235567/5000000000) := imul_nn (2271009053/10000000000) (1307235567/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3337376891/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (185420721/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2271009053/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1307235567/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp22 rp23 h1 h2
  have hx3r : (1835231828218520849/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7370589844680314291/512000000000000000) := imul_nn (1835231828218520849/128000000000000000) (7370589844680314291/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1857311/1048576) (1918177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3687/2048) (30433/1048576) (by norm_num) hx3
  have hc3r : (-2557496047/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-497823419/2500000000) := cos_encl2 _ (3687/2048) (isub (-2557496047/10000000000) (-497823419/2500000000) (imul_py (-2274873919/10000000000) (-568478951/2500000000) pt21.1 hd3.1 (by norm_num)) (imul_px (-17663883/625000000) (17663883/625000000) pt21.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9667684909/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4901917157/5000000000) := sin_encl2 _ (3687/2048) (iadd (9667684909/10000000000) (4901917157/5000000000) (imul_nn (9733708963/10000000000) (486890513/500000000) pt21.2 hd3.1 (by norm_num)) (imul_nx (-33012027/5000000000) (33012027/5000000000) pt21.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2557496047/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-497823419/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9667684909/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4901917157/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1476571463/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-107338249/1000000000) := imul_px (-1476571463/10000000000) (-107338249/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (5211247257/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (176882751/312500000) := imul_nn (5211247257/10000000000) (176882751/312500000) hp3 hs3 (by norm_num)
  have hS3 : (465201357/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (263503193/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (748225631/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4137359583/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4r : (2315804730249219339/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (465032443437965651/25600000000000000) := imul_nn (2315804730249219339/128000000000000000) (465032443437965651/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1448569/262144) (1467783/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (89/16) (9607/262144) (by norm_num) hx4
  have hc4r : (454165777/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7755375429/10000000000) := cos_encl2 _ (89/16) (isub (454165777/625000000) (7755375429/10000000000) (imul_nn (1501698229/2000000000) (1878384179/2500000000) pt24.1 hd4.1 (by norm_num)) (imul_nx (-241838713/10000000000) (241838713/10000000000) pt24.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1718587979/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263842271/2000000000) := sin_encl2 _ (89/16) (iadd (-1718587979/2500000000) (-1263842271/2000000000) (imul_py (-131979947/200000000) (-6594565921/10000000000) pt24.2 hd4.1 (by norm_num)) (imul_px (-137677283/5000000000) (137677283/5000000000) pt24.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (454165777/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7755375429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1718587979/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1263842271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3331773767/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (12117777/31250000) := imul_nn (3331773767/10000000000) (12117777/31250000) hp4 hc4 (by norm_num)
  have hi4 : (-1718588389/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2897370257/10000000000) := imul_px (-1718588389/5000000000) (-2897370257/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1038515839/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (651272057/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1011269883/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5377348909/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp28 rp29 h1 h2
  have hx5r : (5377132065439210947/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1079771895452634791/51200000000000000) := imul_nn (5377132065439210947/256000000000000000) (1079771895452634791/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2259459/1048576) (2348541/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1125/512) (44541/1048576) (by norm_num) hx5
  have hc5r : (-3103497033/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5513480349/10000000000) := cos_encl2 _ (1125/512) (isub (-3103497033/5000000000) (-5513480349/10000000000) (imul_py (-5862881877/10000000000) (-2928796269/5000000000) pt27.1 hd5.1 (by norm_num)) (imul_px (-344112189/10000000000) (344112189/10000000000) pt27.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7844675891/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4175033409/5000000000) := sin_encl2 _ (1125/512) (iadd (7844675891/10000000000) (4175033409/5000000000) (imul_nn (252928659/312500000) (8101025621/10000000000) pt27.2 hd5.1 (by norm_num)) (imul_nx (-249041197/10000000000) (249041197/10000000000) pt27.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-3103497033/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5513480349/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7844675891/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4175033409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2775853211/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2229744077/10000000000) := imul_px (-2775853211/10000000000) (-2229744077/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3172518717/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3734264853/10000000000) := imul_nn (3172518717/10000000000) (3734264853/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (75522687/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4282976493/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7217598249/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4555806881/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp31 rp32 h1 h2
  have hx6r : (5986268386687811261/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2404182855811398401/102400000000000000) := imul_nn (5986268386687811261/256000000000000000) (2404182855811398401/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4754547/1048576) (4853645/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9383/2048) (49549/1048576) (by norm_num) hx6
  have hc6r : (-1773226477/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-208694059/2500000000) := cos_encl2 _ (9383/2048) (isub (-1773226477/10000000000) (-208694059/2500000000) (imul_py (-1304729691/10000000000) (-651636511/5000000000) pt30.1 hd6.1 (by norm_num)) (imul_nx (-234248393/5000000000) (234248393/5000000000) pt30.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-623510741/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9841796399/10000000000) := sin_encl2 _ (9383/2048) (iadd (-623510741/625000000) (-9841796399/10000000000) (imul_py (-9914518669/10000000000) (-4951724793/5000000000) pt30.2 hd6.1 (by norm_num)) (imul_nx (-61653187/10000000000) (61653187/10000000000) pt30.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1773226477/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-208694059/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-623510741/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9841796399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-180979229/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-38086393/1250000000) := imul_px (-180979229/2500000000) (-38086393/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1018189111/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-224514373/625000000) := imul_px (-1018189111/2500000000) (-224514373/625000000) hp6 hs6 (by norm_num)
  have hS6 : (423202267/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3978285349/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (628968361/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2759691897/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7r : (6501285807990680239/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3263777797504518159/128000000000000000) := imul_nn (6501285807990680239/256000000000000000) (3263777797504518159/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (137837/524288) (191891/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (161/512) (27027/524288) (by norm_num) hx7
  have hc7r : (373503167/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1208637341/1250000000) := cos_encl2 _ (161/512) (isub (373503167/400000000) (1208637341/1250000000) (imul_nn (4748510613/5000000000) (9509656677/10000000000) pt33.1 hd7.1 (by norm_num)) (imul_px (-159442051/10000000000) (159442051/10000000000) pt33.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (162414563/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3583186543/10000000000) := sin_encl2 _ (161/512) (iadd (162414563/625000000) (3583186543/10000000000) (imul_nn (3088854969/10000000000) (1546482291/5000000000) pt33.2 hd7.1 (by norm_num)) (imul_px (-490221961/10000000000) (490221961/10000000000) pt33.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (373503167/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1208637341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (162414563/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3583186543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1562559223/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3654577187/10000000000) := imul_nn (1562559223/5000000000) (3654577187/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (17394307/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (677158863/5000000000) := imul_nn (17394307/200000000) (677158863/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2408963757/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (954107817/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (802911431/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (85921269/125000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp37 rp38 h1 h2
  have hx8r : (6947414190749208241/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (13950973303135997443/512000000000000000) := imul_nn (6947414190749208241/256000000000000000) (13950973303135997443/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (262877/131072) (277283/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1055/512) (7203/131072) (by norm_num) hx8
  have hc8r : (-5189004107/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2106004123/5000000000) := cos_encl2 _ (1055/512) (isub (-5189004107/10000000000) (-2106004123/5000000000) (imul_py (-4704057741/10000000000) (-1174238653/2500000000) pt36.1 hd8.1 (by norm_num)) (imul_px (-242473183/5000000000) (242473183/5000000000) pt36.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8552668019/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4541505787/5000000000) := sin_encl2 _ (1055/512) (iadd (8552668019/10000000000) (4541505787/5000000000) (imul_nn (550698581/625000000) (8824502297/10000000000) pt36.2 hd8.1 (by norm_num)) (imul_nx (-258509277/10000000000) (258509277/10000000000) pt36.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-5189004107/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2106004123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8552668019/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4541505787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-917295369/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-653839143/5000000000) := imul_px (-917295369/5000000000) (-653839143/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1327649141/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1605665419/5000000000) := imul_nn (1327649141/5000000000) (1605665419/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (372917097/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (25300737/40000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6669855437/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5042516179/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-25300737/80000000) (-1305209839/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (87046824277/10000000000) (66074689541/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-917295369/625000000) (-653839143/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (8650938281/1250000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (24076548591/2000000000) := iadd (8650938281/1250000000) (24076548591/2000000000) (iadd (10485529019/1250000000) (130844169243/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19467437829/5000000000) (82882150651/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-5042516179/10000000000) (-2918061753/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (1327649141/625000000) (1605665419/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (16162290707/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (33341140287/5000000000) := isub (16162290707/10000000000) (33341140287/5000000000) (isub (41852937411/10000000000) (8792466683/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (2288437/40000000) (917295369/10000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (34653717031/10000000000) (42079723813/10000000000) hT hi8 (by norm_num)
  have hY := iadd (35225826281/10000000000) (21498509591/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24039588401/10000000000) (-3413244651/2000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-1605665419/10000000000) (-580846499/5000000000) hM hi8 (by norm_num)
  have hYI := isub (-22877895403/10000000000) (-3865139459/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1719833717347/10000000000) (-1705416412353/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4094848633/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (111506800551/5000000000) (2524152807/80000000) hw hr8 (by norm_num)
  have g2 := imul_nn (0) (5259965477/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (111506800551/5000000000) (20048691647/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3004948551/10000000000) (0) hwi hr8 (by norm_num)
  have g4 := imul_py (-22091820211/400000000) (-452838926981/10000000000) hw hi8 (by norm_num)
  have hZI := isub (44983397843/1000000000) (22091820211/400000000) g3 g4 (by norm_num)
  have hPR2 : (50032055001/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (106111278423/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (28578340233/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (10484288307/1250000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (50032055001/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (28578340233/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (1/2) (9/16) (6709/512) (1482911/4194304) (50032055001/10000000000) (28578340233/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (6709/512) ≤ t) (h4 : t ≤ (421/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6709/512) ≤ t ∧ t ≤ (421/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp19 rp20 h1 h2
  have hx2r : (2325162217185212463/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145907481508055557/16000000000000000) := imul_nn (2325162217185212463/256000000000000000) (145907481508055557/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1467733/524288) (1487019/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5771/2048) (9643/524288) (by norm_num) hx2
  have hc2r : (-2384771971/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420471921/10000000000) := cos_encl2 _ (5771/2048) (isub (-2384771971/2500000000) (-9420471921/10000000000) (imul_py (-9480581691/10000000000) (-4739489057/5000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-58506193/10000000000) (58506193/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3006059869/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (33553423/100000000) := sin_encl2 _ (5771/2048) (iadd (3006059869/10000000000) (33553423/100000000) (imul_nn (49694251/156250000) (636194021/2000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-34874439/2000000000) (34874439/2000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2384771971/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9420471921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3006059869/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (33553423/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-168628883/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-318943077/500000000) := imul_px (-168628883/250000000) (-318943077/500000000) hp2 hc2 (by norm_num)
  have hi2 : (2035486103/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2372585853/10000000000) := imul_nn (2035486103/10000000000) (2372585853/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (81371117/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (181056923/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2035486103/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2372585853/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp22 rp23 h1 h2
  have hx3r : (3685294922334048601/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (462515773529648579/32000000000000000) := imul_nn (3685294922334048601/256000000000000000) (462515773529648579/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1918171/1048576) (1979173/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1903/1024) (30501/1048576) (by norm_num) hx3
  have hc3r : (-3115469249/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-19971903/78125000) := cos_encl2 _ (1903/1024) (isub (-3115469249/10000000000) (-19971903/78125000) (imul_py (-113461457/400000000) (-354417051/1250000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-34866603/1250000000) (34866603/1250000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1900540397/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (302243039/312500000) := sin_encl2 _ (1903/1024) (iadd (1900540397/2000000000) (302243039/312500000) (imul_nn (1917042243/2000000000) (4794634009/5000000000) pt40.2 hd3.1 (by norm_num)) (imul_nx (-8250923/1000000000) (8250923/1000000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3115469249/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-19971903/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1900540397/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (302243039/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-359743507/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1377998071/10000000000) := imul_px (-359743507/2000000000) (-1377998071/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (512231523/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5584004827/10000000000) := imul_nn (512231523/1000000000) (5584004827/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (291225429/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2243140389/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7157801333/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (198914767/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4r : (4650324434373544611/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (29181496301592419/1600000000000000) := imul_nn (4650324434373544611/256000000000000000) (29181496301592419/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1467733/262144) (1487019/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5771/1024) (9643/262144) (by norm_num) hx4
  have hc4r : (1937255051/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1639630987/2000000000) := cos_encl2 _ (5771/1024) (isub (1937255051/2500000000) (1639630987/2000000000) (imul_nn (79708893/100000000) (7976285839/10000000000) pt41.1 hd4.1 (by norm_num)) (imul_nx (-27733637/1250000000) (27733637/1250000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3162449033/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5733999967/10000000000) := sin_encl2 _ (5771/1024) (iadd (-3162449033/5000000000) (-5733999967/10000000000) (imul_py (-1507872347/2500000000) (-1205481729/2000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-146704339/5000000000) (146704339/5000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1937255051/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1639630987/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3162449033/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5733999967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (444117537/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (819815689/2000000000) := imul_nn (444117537/1250000000) (819815689/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3162449787/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1314524869/5000000000) := imul_px (-3162449787/10000000000) (-1314524869/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (5009067441/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3171109417/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1997675773/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2663770471/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp28 rp29 h1 h2
  have hx5r : (10797718954514117403/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (67757336113513079/3200000000000000) := imul_nn (10797718954514117403/512000000000000000) (67757336113513079/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1174267/524288) (1218821/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2337/1024) (22277/524288) (by norm_num) hx5
  have hc5r : (-856376119/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-155036299/250000000) := cos_encl2 _ (2337/1024) (isub (-856376119/1250000000) (-155036299/250000000) (imul_py (-3264588701/5000000000) (-652328351/1000000000) pt42.1 hd5.1 (by norm_num)) (imul_px (-6436631/200000000) (6436631/200000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (145800523/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (981464129/1250000000) := sin_encl2 _ (2337/1024) (iadd (145800523/200000000) (981464129/1250000000) (imul_nn (3783725467/5000000000) (946786031/1250000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-17339049/625000000) (17339049/625000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-856376119/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-155036299/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (145800523/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (981464129/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-612773107/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1253985677/5000000000) := imul_px (-612773107/2000000000) (-1253985677/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (737052261/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1755697089/5000000000) := imul_nn (737052261/2500000000) (1755697089/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (972600953/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (95856187/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (694356059/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (110486689/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp31 rp32 h1 h2
  have hx6r : (12020914279044754789/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (150866147309077169/6400000000000000) := imul_nn (12020914279044754789/512000000000000000) (150866147309077169/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2426819/524288) (2476605/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (9577/2048) (24893/524288) (by norm_num) hx6
  have hc6r : (-52225161/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (28444423/2500000000) := cos_encl2 _ (9577/2048) (isub (-52225161/625000000) (28444423/2500000000) (imul_py (-9027899/250000000) (-90177231/2500000000) pt43.1 hd6.1 (by norm_num)) (imul_nx (-59310827/1250000000) (59310827/1250000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-10010623289/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9965067759/10000000000) := sin_encl2 _ (9577/2048) (iadd (-10010623289/10000000000) (-9965067759/10000000000) (imul_py (-9993477637/10000000000) (-9982213411/10000000000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-4286413/2500000000) (4286413/2500000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-52225161/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (28444423/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-10010623289/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9965067759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-85283359/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (11612391/2500000000) := imul_px (-85283359/2500000000) (11612391/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-4086821187/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-909305923/2500000000) := imul_px (-4086821187/10000000000) (-909305923/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (160406847/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (970174261/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2856739403/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1300427857/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7r : (13055111190005828711/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (204807043188165471/8000000000000000) := imul_nn (13055111190005828711/512000000000000000) (204807043188165471/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (383275/1048576) (491221/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (427/1024) (53973/1048576) (by norm_num) hx7
  have hc7r : (8922530133/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351583327/10000000000) := cos_encl2 _ (427/1024) (isub (8922530133/10000000000) (9351583327/10000000000) (imul_nn (2282750177/2500000000) (571444547/625000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-8338823/400000000) (8338823/400000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (714827297/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2260371247/5000000000) := sin_encl2 _ (427/1024) (iadd (714827297/2000000000) (2260371247/5000000000) (imul_nn (808951371/2000000000) (1012530531/2500000000) pt44.2 hd7.1 (by norm_num)) (imul_px (-47062037/1000000000) (47062037/1000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8922530133/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (9351583327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (714827297/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2260371247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2986209057/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (8836419/25000000) := imul_nn (2986209057/10000000000) (8836419/25000000) hp7 hc7 (by norm_num)
  have hi7 : (1196198677/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (17086807/100000000) := imul_nn (1196198677/10000000000) (17086807/100000000) hp7 hs7 (by norm_num)
  have hS7 : (4590277527/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1853816161/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25330863/62500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (107974877/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp37 rp38 h1 h2
  have hx8r : (13950973303123746809/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (875444889047586067/32000000000000000) := imul_nn (13950973303123746809/512000000000000000) (875444889047586067/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2217661/1048576) (2332995/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1111/512) (57667/1048576) (by norm_num) hx8
  have hc8r : (-1218674907/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2588254189/5000000000) := cos_encl2 _ (1111/512) (isub (-1218674907/2000000000) (-2588254189/5000000000) (imul_py (-2819602707/5000000000) (-5630677499/10000000000) pt45.1 hd8.1 (by norm_num)) (imul_px (-454169121/10000000000) (454169121/10000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (247989711/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8568421649/10000000000) := sin_encl2 _ (1111/512) (iadd (247989711/312500000) (8568421649/10000000000) (imul_nn (8245801881/10000000000) (206457263/250000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-310131129/10000000000) (310131129/10000000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1218674907/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2588254189/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (247989711/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8568421649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2154334099/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-803560583/5000000000) := imul_px (-2154334099/10000000000) (-803560583/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (615935661/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3029395751/10000000000) := imul_nn (615935661/2500000000) (3029395751/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (608985857/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2904071739/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1629170181/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (9939787879/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9r : (3685294922335605089/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (925031547058923731/32000000000000000) := imul_nn (3685294922335605089/128000000000000000) (925031547058923731/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (3836343/1048576) (3958345/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1903/512) (61001/1048576) (by norm_num) hx9
  have hc9r : (-217682207/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8060137481/10000000000) := cos_encl2 _ (1903/512) (isub (-217682207/250000000) (-8060137481/10000000000) (imul_py (-8390812223/10000000000) (-4188306769/5000000000) pt46.1 hd9.1 (by norm_num)) (imul_nx (-316476057/10000000000) (316476057/10000000000) pt46.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1185639567/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-247135993/500000000) := sin_encl2 _ (1903/512) (iadd (-1185639567/2000000000) (-247135993/500000000) (imul_py (-1360015401/2500000000) (-5430856091/10000000000) pt46.2 hd9.1 (by norm_num)) (imul_nx (-488136231/10000000000) (488136231/10000000000) pt46.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-217682207/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8060137481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1185639567/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-247135993/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2902430811/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-468393411/2000000000) := imul_px (-2902430811/10000000000) (-468393411/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-247008361/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-718082483/5000000000) := imul_px (-247008361/1250000000) (-718082483/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-466487383/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3466176423/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1135153459/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8503622913/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-433272053/2500000000) (58310923/2500000000) hM hS9 (by norm_num)
  have e2 := imul_nn (59498004347/10000000000) (2237515779/200000000) hT hI9 (by norm_num)
  have e3 := icmul (-26121877299/10000000000) (-4215540699/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7910759709/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (91031329147/10000000000) := iadd (7910759709/2500000000) (91031329147/10000000000) (iadd (11552983227/2000000000) (56054516321/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6137224633/10000000000) (22800941783/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-4251811457/10000000000) (-1986518553/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-2223075249/1250000000) (-6462742347/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (4387389307/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (13527659403/2000000000) := isub (4387389307/5000000000) (13527659403/2000000000) (isub (-25941913/62500000) (49853695023/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (512305293/5000000000) (725607703/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-6499407499/2500000000) (-2352351259/1250000000) hT hi9 (by norm_num)
  have hY := iadd (-2497301941/1000000000) (-8683797333/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19092552679/5000000000) (-15344000949/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (157080543/2500000000) (247008361/2500000000) hM hi9 (by norm_num)
  have hYI := isub (-19586569401/5000000000) (-3131632407/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-177529/1024) (-859604358673/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (421/256) hT h2s (by norm_num)
  have g1 := imul_nx (402633017669/10000000000) (251594550511/5000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-2599763/8000000) (0) hwi hi9 (by norm_num)
  have hZ := iadd (399383313919/10000000000) (251594550511/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-477313817/1000000000) (0) hwi hr9 (by norm_num)
  have g4 := imul_nx (246906732909/10000000000) (171293544219/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-21710014163/625000000) (-246906732909/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5503103727/1250000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (21635399439/2000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10608321127/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (21234673241/2500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5503103727/1250000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10608321127/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (1/2) (9/16) (421/32) (699051/2097152) (5503103727/1250000000) (10608321127/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3341/256) ≤ t) (h4 : t ≤ (6709/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3341/256) ≤ t ∧ t ≤ (6709/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1157902365123832887/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2325162217191317653/256000000000000000) := imul_nn (1157902365123832887/128000000000000000) (2325162217191317653/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1448569/524288) (1467783/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (89/32) (9607/524288) (by norm_num) hx2
  have hc2r : (-471118487/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9291580469/10000000000) := cos_encl2 _ (89/32) (isub (-471118487/500000000) (-9291580469/10000000000) (imul_py (-292430019/312500000) (-9356189601/10000000000) pt18.1 hd2.1 (by norm_num)) (imul_px (-16152283/2500000000) (16152283/2500000000) pt18.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3353886409/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (231088729/625000000) := sin_encl2 _ (89/32) (iadd (3353886409/10000000000) (231088729/625000000) (imul_nn (3525357063/10000000000) (352594901/1000000000) pt18.2 hd2.1 (by norm_num)) (imul_nx (-85735327/5000000000) (85735327/5000000000) pt18.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-471118487/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9291580469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3353886409/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (231088729/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3190074707/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6024843063/10000000000) := imul_px (-3190074707/5000000000) (-6024843063/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1087362873/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (500725201/2000000000) := imul_nn (1087362873/5000000000) (500725201/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1809925293/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3975156937/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1087362873/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (500725201/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1835231828218520849/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7370589844680314291/512000000000000000) := imul_nn (1835231828218520849/128000000000000000) (7370589844680314291/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1857311/1048576) (1918177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3687/2048) (30433/1048576) (by norm_num) hx3
  have hc3r : (-2557496047/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-497823419/2500000000) := cos_encl2 _ (3687/2048) (isub (-2557496047/10000000000) (-497823419/2500000000) (imul_py (-2274873919/10000000000) (-568478951/2500000000) pt21.1 hd3.1 (by norm_num)) (imul_px (-17663883/625000000) (17663883/625000000) pt21.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9667684909/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4901917157/5000000000) := sin_encl2 _ (3687/2048) (iadd (9667684909/10000000000) (4901917157/5000000000) (imul_nn (9733708963/10000000000) (486890513/500000000) pt21.2 hd3.1 (by norm_num)) (imul_nx (-33012027/5000000000) (33012027/5000000000) pt21.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2557496047/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-497823419/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9667684909/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4901917157/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1378587713/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1002153799/10000000000) := imul_px (-1378587713/10000000000) (-1002153799/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4865433601/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (105692797/200000000) := imul_nn (4865433601/10000000000) (105692797/200000000) hp3 hs3 (by norm_num)
  have hS3 : (2241262873/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1486501569/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7040159347/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1557653171/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2315804730249219339/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (465032443437965651/25600000000000000) := imul_nn (2315804730249219339/128000000000000000) (465032443437965651/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1448569/262144) (1467783/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (89/16) (9607/262144) (by norm_num) hx4
  have hc4r : (454165777/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7755375429/10000000000) := cos_encl2 _ (89/16) (isub (454165777/625000000) (7755375429/10000000000) (imul_nn (1501698229/2000000000) (1878384179/2500000000) pt24.1 hd4.1 (by norm_num)) (imul_nx (-241838713/10000000000) (241838713/10000000000) pt24.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1718587979/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263842271/2000000000) := sin_encl2 _ (89/16) (iadd (-1718587979/2500000000) (-1263842271/2000000000) (imul_py (-131979947/200000000) (-6594565921/10000000000) pt24.2 hd4.1 (by norm_num)) (imul_px (-137677283/5000000000) (137677283/5000000000) pt24.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (454165777/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7755375429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1718587979/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1263842271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (95476561/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (355585649/1000000000) := imul_nn (95476561/312500000) (355585649/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-630381059/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-531380037/2000000000) := imul_px (-630381059/2000000000) (-531380037/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (211860513/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1632214907/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (972063513/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (513136567/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5377132065439210947/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1079771895452634791/51200000000000000) := imul_nn (5377132065439210947/256000000000000000) (1079771895452634791/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2259459/1048576) (2348541/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1125/512) (44541/1048576) (by norm_num) hx5
  have hc5r : (-3103497033/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5513480349/10000000000) := cos_encl2 _ (1125/512) (isub (-3103497033/5000000000) (-5513480349/10000000000) (imul_py (-5862881877/10000000000) (-2928796269/5000000000) pt27.1 hd5.1 (by norm_num)) (imul_px (-344112189/10000000000) (344112189/10000000000) pt27.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7844675891/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4175033409/5000000000) := sin_encl2 _ (1125/512) (iadd (7844675891/10000000000) (4175033409/5000000000) (imul_nn (252928659/312500000) (8101025621/10000000000) pt27.2 hd5.1 (by norm_num)) (imul_nx (-249041197/10000000000) (249041197/10000000000) pt27.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-3103497033/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5513480349/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7844675891/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4175033409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-100408581/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-504091557/2500000000) := imul_px (-100408581/400000000) (-504091557/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2868920997/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (844227447/2500000000) := imul_nn (2868920997/10000000000) (844227447/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (27862983/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (22562467/50000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6757175049/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4254137729/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5986268386687811261/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2404182855811398401/102400000000000000) := imul_nn (5986268386687811261/256000000000000000) (2404182855811398401/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4754547/1048576) (4853645/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9383/2048) (49549/1048576) (by norm_num) hx6
  have hc6r : (-1773226477/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-208694059/2500000000) := cos_encl2 _ (9383/2048) (isub (-1773226477/10000000000) (-208694059/2500000000) (imul_py (-1304729691/10000000000) (-651636511/5000000000) pt30.1 hd6.1 (by norm_num)) (imul_nx (-234248393/5000000000) (234248393/5000000000) pt30.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-623510741/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9841796399/10000000000) := sin_encl2 _ (9383/2048) (iadd (-623510741/625000000) (-9841796399/10000000000) (imul_py (-9914518669/10000000000) (-4951724793/5000000000) pt30.2 hd6.1 (by norm_num)) (imul_nx (-61653187/10000000000) (61653187/10000000000) pt30.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1773226477/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-208694059/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-623510741/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9841796399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-16180589/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-272411439/10000000000) := imul_px (-16180589/250000000) (-272411439/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3641279633/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3211660573/10000000000) := imul_px (-3641279633/10000000000) (-3211660573/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (106953737/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4240081961/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (389486927/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1059322977/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6501285807990680239/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3263777797504518159/128000000000000000) := imul_nn (6501285807990680239/256000000000000000) (3263777797504518159/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (137837/524288) (191891/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (161/512) (27027/524288) (by norm_num) hx7
  have hc7r : (373503167/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1208637341/1250000000) := cos_encl2 _ (161/512) (isub (373503167/400000000) (1208637341/1250000000) (imul_nn (4748510613/5000000000) (9509656677/10000000000) pt33.1 hd7.1 (by norm_num)) (imul_px (-159442051/10000000000) (159442051/10000000000) pt33.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (162414563/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3583186543/10000000000) := sin_encl2 _ (161/512) (iadd (162414563/625000000) (3583186543/10000000000) (imul_nn (3088854969/10000000000) (1546482291/5000000000) pt33.2 hd7.1 (by norm_num)) (imul_px (-490221961/10000000000) (490221961/10000000000) pt33.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (373503167/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1208637341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (162414563/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3583186543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2767246153/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (101127341/312500000) := imul_nn (2767246153/10000000000) (101127341/312500000) hp7 hc7 (by norm_num)
  have hi7 : (770120077/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (299807159/2500000000) := imul_nn (770120077/10000000000) (299807159/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (4906320893/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7476156873/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3886015493/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6495843521/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-408852329/1250000000) (-919935167/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (50715538133/10000000000) (3404735483/400000000) hT hI7 (by norm_num)
  have e3 := icmul (19370723071/10000000000) (707891387/312500000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (16703860643/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (847448329/80000000) := iadd (16703860643/2500000000) (847448329/80000000) (iadd (47444719501/10000000000) (83278516741/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16007830179/2500000000) (97963938401/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2841931541/10000000000) (-1457255809/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (5390840539/10000000000) (2098650113/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (57093976073/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (95415029403/10000000000) := isub (57093976073/10000000000) (95415029403/10000000000) (isub (2619543061/400000000) (50402934971/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-707891387/5000000000) (-1037717307/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (10050668661/10000000000) (1571411117/1000000000) hT hi7 (by norm_num)
  have hY := iadd (8634885887/10000000000) (14676393863/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (36114724207/10000000000) (21201979087/5000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-524662529/10000000000) (-72198757/2500000000) hM hi7 (by norm_num)
  have hYI := isub (7280703847/2000000000) (42928620703/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1719755592347/10000000000) (-1705338287353/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8156738281/5000000000) (32758789063/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-556525792717/10000000000) (-117977270381/2500000000) hw hr7 (by norm_num)
  have g2 := imul_nn (628166791/5000000000) (3928527793/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-111053891827/2000000000) (-467980553731/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (180573621/400000000) (1325123693/1250000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-206238015327/10000000000) (-32832881329/2500000000) hw hi7 (by norm_num)
  have hZI := isub (135845865841/10000000000) (216839004871/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6608361867/1250000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (48021200557/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (37246878409/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (79794686511/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6608361867/1250000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (37246878409/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (9/16) (5/8) (6709/512) (5615035/16777216) (6608361867/1250000000) (37246878409/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (6709/512) ≤ t) (h4 : t ≤ (421/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6709/512) ≤ t ∧ t ≤ (421/32) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2325162217185212463/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145907481508055557/16000000000000000) := imul_nn (2325162217185212463/256000000000000000) (145907481508055557/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1467733/524288) (1487019/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5771/2048) (9643/524288) (by norm_num) hx2
  have hc2r : (-2384771971/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420471921/10000000000) := cos_encl2 _ (5771/2048) (isub (-2384771971/2500000000) (-9420471921/10000000000) (imul_py (-9480581691/10000000000) (-4739489057/5000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-58506193/10000000000) (58506193/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3006059869/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (33553423/100000000) := sin_encl2 _ (5771/2048) (iadd (3006059869/10000000000) (33553423/100000000) (imul_nn (49694251/156250000) (636194021/2000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-34874439/2000000000) (34874439/2000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2384771971/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9420471921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3006059869/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (33553423/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3229591263/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-610841881/1000000000) := imul_px (-3229591263/5000000000) (-610841881/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1949188193/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1135997939/5000000000) := imul_nn (1949188193/10000000000) (1135997939/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1770408737/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (389158119/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1949188193/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1135997939/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3685294922334048601/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (462515773529648579/32000000000000000) := imul_nn (3685294922334048601/256000000000000000) (462515773529648579/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1918171/1048576) (1979173/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1903/1024) (30501/1048576) (by norm_num) hx3
  have hc3r : (-3115469249/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-19971903/78125000) := cos_encl2 _ (1903/1024) (isub (-3115469249/10000000000) (-19971903/78125000) (imul_py (-113461457/400000000) (-354417051/1250000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-34866603/1250000000) (34866603/1250000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1900540397/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (302243039/312500000) := sin_encl2 _ (1903/1024) (iadd (1900540397/2000000000) (302243039/312500000) (imul_nn (1917042243/2000000000) (4794634009/5000000000) pt40.2 hd3.1 (by norm_num)) (imul_nx (-8250923/1000000000) (8250923/1000000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3115469249/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-19971903/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1900540397/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (302243039/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1679356507/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-257311073/2000000000) := imul_px (-1679356507/10000000000) (-257311073/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4782403023/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1042691213/2000000000) := imul_nn (4782403023/10000000000) (1042691213/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1861460967/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (104201033/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (420724451/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7485451943/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4650324434373544611/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (29181496301592419/1600000000000000) := imul_nn (4650324434373544611/256000000000000000) (29181496301592419/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1467733/262144) (1487019/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5771/1024) (9643/262144) (by norm_num) hx4
  have hc4r : (1937255051/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1639630987/2000000000) := cos_encl2 _ (5771/1024) (isub (1937255051/2500000000) (1639630987/2000000000) (imul_nn (79708893/100000000) (7976285839/10000000000) pt41.1 hd4.1 (by norm_num)) (imul_nx (-27733637/1250000000) (27733637/1250000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3162449033/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5733999967/10000000000) := sin_encl2 _ (5771/1024) (iadd (-3162449033/5000000000) (-5733999967/10000000000) (imul_py (-1507872347/2500000000) (-1205481729/2000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-146704339/5000000000) (146704339/5000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1937255051/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1639630987/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3162449033/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5733999967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (814515137/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (234929491/625000000) := imul_nn (814515137/2500000000) (234929491/625000000) hp4 hc4 (by norm_num)
  have hi4 : (-289997951/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2410849189/10000000000) := imul_px (-289997951/1000000000) (-2410849189/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1023904303/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6363897681/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1915805853/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2537301377/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (10797718954514117403/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (67757336113513079/3200000000000000) := imul_nn (10797718954514117403/512000000000000000) (67757336113513079/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1174267/524288) (1218821/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2337/1024) (22277/524288) (by norm_num) hx5
  have hc5r : (-856376119/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-155036299/250000000) := cos_encl2 _ (2337/1024) (isub (-856376119/1250000000) (-155036299/250000000) (imul_py (-3264588701/5000000000) (-652328351/1000000000) pt42.1 hd5.1 (by norm_num)) (imul_px (-6436631/200000000) (6436631/200000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (145800523/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (981464129/1250000000) := sin_encl2 _ (2337/1024) (iadd (145800523/200000000) (981464129/1250000000) (imul_nn (3783725467/5000000000) (946786031/1250000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-17339049/625000000) (17339049/625000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-856376119/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-155036299/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (145800523/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (981464129/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-692666289/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-566992059/2500000000) := imul_px (-692666289/2500000000) (-566992059/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (333259611/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (793841749/2500000000) := imul_nn (333259611/1250000000) (793841749/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2348856359/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (819185889/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3248844297/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (32999879/40000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12020914279044754789/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (150866147309077169/6400000000000000) := imul_nn (12020914279044754789/512000000000000000) (150866147309077169/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2426819/524288) (2476605/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (9577/2048) (24893/524288) (by norm_num) hx6
  have hc6r : (-52225161/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (28444423/2500000000) := cos_encl2 _ (9577/2048) (isub (-52225161/625000000) (28444423/2500000000) (imul_py (-9027899/250000000) (-90177231/2500000000) pt43.1 hd6.1 (by norm_num)) (imul_nx (-59310827/1250000000) (59310827/1250000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-10010623289/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9965067759/10000000000) := sin_encl2 _ (9577/2048) (iadd (-10010623289/10000000000) (-9965067759/10000000000) (imul_py (-9993477637/10000000000) (-9982213411/10000000000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-4286413/2500000000) (4286413/2500000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-52225161/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (28444423/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-10010623289/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9965067759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-152496503/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (8305719/2000000000) := imul_px (-152496503/5000000000) (8305719/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1826927163/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-650377511/2000000000) := imul_px (-1826927163/5000000000) (-650377511/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2043863353/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (103436451/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (710958567/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (999616439/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13055111190005828711/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (204807043188165471/8000000000000000) := imul_nn (13055111190005828711/512000000000000000) (204807043188165471/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (383275/1048576) (491221/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (427/1024) (53973/1048576) (by norm_num) hx7
  have hc7r : (8922530133/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351583327/10000000000) := cos_encl2 _ (427/1024) (isub (8922530133/10000000000) (9351583327/10000000000) (imul_nn (2282750177/2500000000) (571444547/625000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-8338823/400000000) (8338823/400000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (714827297/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2260371247/5000000000) := sin_encl2 _ (427/1024) (iadd (714827297/2000000000) (2260371247/5000000000) (imul_nn (808951371/2000000000) (1012530531/2500000000) pt44.2 hd7.1 (by norm_num)) (imul_px (-47062037/1000000000) (47062037/1000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8922530133/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (9351583327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (714827297/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2260371247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (330530493/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3129808169/10000000000) := imul_nn (330530493/1250000000) (3129808169/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (132402029/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1513011893/10000000000) := imul_nn (132402029/1250000000) (1513011893/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4688107297/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7267266209/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (7806101/20000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (813886761/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-3179428967/10000000000) (-439510059/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (51143683211/10000000000) (21415395399/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (2313713451/1250000000) (21908657183/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (16618490463/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (105812198543/10000000000) := iadd (16618490463/2500000000) (105812198543/10000000000) (iadd (11991063561/2500000000) (1048794267/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (61430687217/10000000000) (95609971063/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-178037729/625000000) (-1463643937/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (926814203/1250000000) (10591083251/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (52303247903/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (91044061103/10000000000) := isub (52303247903/10000000000) (91044061103/10000000000) (isub (31447165577/5000000000) (98458574727/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-684645537/5000000000) (-991591479/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (6939728223/5000000000) (9952781359/5000000000) hT hi7 (by norm_num)
  have hY := iadd (3127541343/2500000000) (18913971239/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8662222959/2500000000) (10294134681/2500000000) hT hr7 (by norm_num)
  have v2 := imul_py (-41371419/625000000) (-397206087/10000000000) hM hi7 (by norm_num)
  have hYI := isub (35046097923/10000000000) (10459620357/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-177521/1024) (-859565296173/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (16379394531/10000000000) (421/128) hT h2s (by norm_num)
  have g1 := imul_py (-271292322251/5000000000) (-18183202631/400000000) hw hr7 (by norm_num)
  have g2 := imul_nn (346986411/2000000000) (124409767/250000000) hwi hi7 (by norm_num)
  have hZ := iadd (-540849712447/10000000000) (-89920735019/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4331111479/10000000000) (10294134681/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-262296273689/10000000000) (-91046551417/5000000000) hw hi7 (by norm_num)
  have hZI := isub (186424214313/10000000000) (27259040837/1000000000) g3 g4 (by norm_num)
  have hPR2 : (50578289179/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (47102345577/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (33603343073/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (19191534013/2500000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (50578289179/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (33603343073/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (9/16) (5/8) (421/32) (5615035/16777216) (50578289179/10000000000) (33603343073/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1657/128) ≤ t) (h4 : t ≤ (3341/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1657/128) ≤ t ∧ t ≤ (3341/256) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (574272439093143099/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1157902365126873197/128000000000000000) := imul_nn (574272439093143099/64000000000000000) (1157902365126873197/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2820481/1048576) (2897535/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (349/128) (38527/1048576) (by norm_num) hx2
  have hc2r : (-9299192657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2249178421/2500000000) := cos_encl2 _ (349/128) (isub (-9299192657/10000000000) (-2249178421/2500000000) (imul_py (-73208333/80000000) (-2286216179/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-18518879/1250000000) (18518879/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1846612023/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (218420237/500000000) := sin_encl2 _ (349/128) (iadd (1846612023/5000000000) (218420237/500000000) (imul_nn (4029453543/10000000000) (4032175243/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-336229497/10000000000) (336229497/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9299192657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2249178421/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1846612023/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (218420237/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-188430679/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-558631831/1000000000) := imul_px (-188430679/312500000) (-558631831/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (2293229043/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1416280319/5000000000) := imul_nn (2293229043/10000000000) (1416280319/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (124069321/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (441368169/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2293229043/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1416280319/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3r : (910200281160756973/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3670463656443125659/256000000000000000) := imul_nn (910200281160756973/64000000000000000) (3670463656443125659/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (433947/262144) (464357/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (3509/2048) (15205/262144) (by norm_num) hx3
  have hc3r : (-1995138391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-422235221/5000000000) := cos_encl2 _ (3509/2048) (isub (-1995138391/10000000000) (-422235221/5000000000) (imul_py (-71049979/500000000) (-1418609253/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-574138811/10000000000) (574138811/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9799450907/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990472311/5000000000) := sin_encl2 _ (3509/2048) (iadd (9799450907/10000000000) (4990472311/5000000000) (imul_nn (2470468099/2500000000) (9898523133/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-82421489/10000000000) (82421489/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1995138391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-422235221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9799450907/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4990472311/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-200817863/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-39679251/1000000000) := imul_px (-200817863/2000000000) (-39679251/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2302240867/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5023090073/10000000000) := imul_nn (2302240867/5000000000) (5023090073/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2966128957/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (200844459/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6897710777/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7855650711/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp53 rp54 h1 h2
  have hx4r : (1148544878187056703/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (231580473025226299/12800000000000000) := imul_nn (1148544878187056703/64000000000000000) (231580473025226299/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5640727/1048576) (5794281/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11167/2048) (76777/1048576) (by norm_num) hx4
  have hc4r : (1546510569/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7285294599/10000000000) := cos_encl2 _ (11167/2048) (isub (1546510569/2500000000) (7285294599/10000000000) (imul_nn (1345325699/2000000000) (337235419/500000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-540586219/10000000000) (540586219/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1575372829/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3434687353/5000000000) := sin_encl2 _ (11167/2048) (iadd (-1575372829/2000000000) (-3434687353/5000000000) (imul_py (-7383014891/10000000000) (-184080599/250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-246924627/5000000000) (246924627/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1546510569/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7285294599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1575372829/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3434687353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2385044591/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3063090187/10000000000) := imul_nn (2385044591/10000000000) (3063090187/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1655907317/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-331063147/1250000000) := imul_px (-1655907317/5000000000) (-331063147/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1337793387/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7079979367/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3585896143/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1041429107/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5r : (2666838620901757719/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (537713206544530159/25600000000000000) := imul_nn (2666838620901757719/128000000000000000) (537713206544530159/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1040595/524288) (1129773/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4239/2048) (44589/524288) (by norm_num) hx5
  have hc5r : (-553247369/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2010831501/5000000000) := cos_encl2 _ (4239/2048) (isub (-553247369/1000000000) (-2010831501/5000000000) (imul_py (-598215259/1250000000) (-238420731/500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-373375809/5000000000) (373375809/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (8341717403/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4593746101/5000000000) := sin_encl2 _ (4239/2048) (iadd (8341717403/10000000000) (4593746101/5000000000) (imul_nn (8748727599/10000000000) (4390241003/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-101752549/2500000000) (101752549/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-553247369/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2010831501/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (8341717403/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4593746101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2023314041/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1330036747/10000000000) := imul_px (-2023314041/10000000000) (-1330036747/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (275875693/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (42000159/125000000) := imul_nn (275875693/1000000000) (42000159/125000000) hp5 hs5 (by norm_num)
  have hS5 : (3327859507/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (287497131/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6344653073/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1713431651/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp57 rp58 h1 h2
  have hx6r : (2968945440509339497/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1197253677338781049/51200000000000000) := imul_nn (2968945440509339497/128000000000000000) (1197253677338781049/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2278203/524288) (2377413/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (9093/2048) (49605/524288) (by norm_num) hx6
  have hc6r : (-225133589/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-17676091/100000000) := cos_encl2 _ (9093/2048) (isub (-225133589/625000000) (-17676091/100000000) (imul_py (-1345447681/5000000000) (-1339425581/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-455621031/5000000000) (455621031/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1977149621/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4666723529/5000000000) := sin_encl2 _ (9093/2048) (iadd (-1977149621/2000000000) (-4666723529/5000000000) (imul_py (-9631151653/10000000000) (-958804351/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-63649113/2500000000) (63649113/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-225133589/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-17676091/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1977149621/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4666723529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-587740939/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-515711779/10000000000) := imul_px (-587740939/5000000000) (-515711779/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3226006223/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-544619123/2000000000) := imul_px (-3226006223/10000000000) (-544619123/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2152377629/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5234230841/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (62372937/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (73050783/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-981418283/5000000000) (-672618009/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (807437161/200000000) (38134791563/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1763222817/2500000000) (-1547135337/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3919516277/1250000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (72502694443/10000000000) := iadd (3919516277/1250000000) (72502694443/10000000000) (iadd (9602255371/2500000000) (75596965117/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1114528041/400000000) (34155400859/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-219152349/1000000000) (-48728857/500000000) hM hI6 (by norm_num)
  have f3 := icmul (-9678018669/5000000000) (-1633857369/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (9035270371/2000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (44929181273/5000000000) := isub (9035270371/2000000000) (44929181273/5000000000) (isub (5767555633/2000000000) (8812790651/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (16115993/1000000000) (88161141/2000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-5262737691/1250000000) (-35251323703/10000000000) hT hi6 (by norm_num)
  have hY := iadd (-20970370799/5000000000) (-17405258999/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7670478427/5000000000) (-6676050139/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (850967379/10000000000) (604876167/5000000000) hM hi6 (by norm_num)
  have hYI := isub (-4137677297/2500000000) (-3763508759/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-852903518677/5000000000) (-838882141113/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1657/512) (6117553711/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (5407767517/625000000) (100257262989/5000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-15788213073/10000000000) (-352513237/400000000) hwi hi6 (by norm_num)
  have hZ := iadd (70736067199/10000000000) (191701695053/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-287642941/500000000) (-834506267/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (456871255993/10000000000) (22011776471/400000000) hw hi6 (by norm_num)
  have hZI := isub (-111209454119/2000000000) (-458540268527/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1554494831/312500000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (19227117757/2000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8243396371/2000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (917651023/100000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1554494831/312500000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8243396371/2000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (5/8) (11/16) (3341/256) (1368723/4194304) (1554494831/312500000) (8243396371/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1657/128) ≤ t) (h4 : t ≤ (3341/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1657/128) ≤ t ∧ t ≤ (3341/256) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2r : (574272439093143099/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1157902365126873197/128000000000000000) := imul_nn (574272439093143099/64000000000000000) (1157902365126873197/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2820481/1048576) (2897535/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (349/128) (38527/1048576) (by norm_num) hx2
  have hc2r : (-9299192657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2249178421/2500000000) := cos_encl2 _ (349/128) (isub (-9299192657/10000000000) (-2249178421/2500000000) (imul_py (-73208333/80000000) (-2286216179/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-18518879/1250000000) (18518879/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1846612023/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (218420237/500000000) := sin_encl2 _ (349/128) (iadd (1846612023/5000000000) (218420237/500000000) (imul_nn (4029453543/10000000000) (4032175243/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-336229497/10000000000) (336229497/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9299192657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2249178421/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1846612023/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (218420237/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2887069489/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5349476719/10000000000) := imul_px (-2887069489/5000000000) (-5349476719/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1098001823/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (135623473/500000000) := imul_nn (1098001823/5000000000) (135623473/500000000) hp2 hs2 (by norm_num)
  have hS2 : (2112930511/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4650523281/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1098001823/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (135623473/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3r : (910200281160756973/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3670463656443125659/256000000000000000) := imul_nn (910200281160756973/64000000000000000) (3670463656443125659/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (433947/262144) (464357/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (3509/2048) (15205/262144) (by norm_num) hx3
  have hc3r : (-1995138391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-422235221/5000000000) := cos_encl2 _ (3509/2048) (isub (-1995138391/10000000000) (-422235221/5000000000) (imul_py (-71049979/500000000) (-1418609253/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-574138811/10000000000) (574138811/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9799450907/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990472311/5000000000) := sin_encl2 _ (3509/2048) (iadd (9799450907/10000000000) (4990472311/5000000000) (imul_nn (2470468099/2500000000) (9898523133/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-82421489/10000000000) (82421489/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1995138391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-422235221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9799450907/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4990472311/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-234364767/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1481847/40000000) := imul_px (-234364767/2500000000) (-1481847/40000000) hp3 hc3 (by norm_num)
  have hi3 : (2149466433/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (586220427/1250000000) := imul_nn (2149466433/5000000000) (586220427/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (1644200977/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4280061531/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (101483383/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1850558219/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp63 rp64 h1 h2
  have hx4r : (1148544878187056703/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (231580473025226299/12800000000000000) := imul_nn (1148544878187056703/64000000000000000) (231580473025226299/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5640727/1048576) (5794281/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11167/2048) (76777/1048576) (by norm_num) hx4
  have hc4r : (1546510569/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7285294599/10000000000) := cos_encl2 _ (11167/2048) (isub (1546510569/2500000000) (7285294599/10000000000) (imul_nn (1345325699/2000000000) (337235419/500000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-540586219/10000000000) (540586219/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1575372829/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3434687353/5000000000) := sin_encl2 _ (11167/2048) (iadd (-1575372829/2000000000) (-3434687353/5000000000) (imul_py (-7383014891/10000000000) (-184080599/250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-246924627/5000000000) (246924627/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1546510569/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7285294599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1575372829/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3434687353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2187095261/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1404433169/5000000000) := imul_nn (2187095261/10000000000) (1404433169/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1518473841/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2428689653/10000000000) := imul_px (-1518473841/5000000000) (-2428689653/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1095099443/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7088927869/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (345798883/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4973543223/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5r : (2666838620901757719/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (537713206544530159/25600000000000000) := imul_nn (2666838620901757719/128000000000000000) (537713206544530159/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1040595/524288) (1129773/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4239/2048) (44589/524288) (by norm_num) hx5
  have hc5r : (-553247369/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2010831501/5000000000) := cos_encl2 _ (4239/2048) (isub (-553247369/1000000000) (-2010831501/5000000000) (imul_py (-598215259/1250000000) (-238420731/500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-373375809/5000000000) (373375809/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (8341717403/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4593746101/5000000000) := sin_encl2 _ (4239/2048) (iadd (8341717403/10000000000) (4593746101/5000000000) (imul_nn (8748727599/10000000000) (4390241003/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-101752549/2500000000) (101752549/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-553247369/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2010831501/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (8341717403/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4593746101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1829690837/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-601378539/5000000000) := imul_px (-1829690837/10000000000) (-601378539/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (623688487/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (5934517/19531250) := imul_nn (623688487/2500000000) (5934517/19531250) hp5 hs5 (by norm_num)
  have hS5 : (1822903189/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5886170791/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2976371389/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8012015927/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (2968945440509339497/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1197253677338781049/51200000000000000) := imul_nn (2968945440509339497/128000000000000000) (1197253677338781049/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2278203/524288) (2377413/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (9093/2048) (49605/524288) (by norm_num) hx6
  have hc6r : (-225133589/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-17676091/100000000) := cos_encl2 _ (9093/2048) (isub (-225133589/625000000) (-17676091/100000000) (imul_py (-1345447681/5000000000) (-1339425581/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-455621031/5000000000) (455621031/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1977149621/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4666723529/5000000000) := sin_encl2 _ (9093/2048) (iadd (-1977149621/2000000000) (-4666723529/5000000000) (imul_py (-9631151653/10000000000) (-958804351/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-63649113/2500000000) (63649113/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-225133589/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-17676091/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1977149621/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4666723529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-262737191/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-461076009/10000000000) := imul_px (-262737191/2500000000) (-461076009/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-360529511/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2434604189/10000000000) := imul_px (-360529511/1250000000) (-2434604189/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1297428807/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2712547391/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (306850669/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2788705869/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-42383553/250000000) (-648714403/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (3972277801/1000000000) (36394790267/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-788211573/1250000000) (-1383228027/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (15860871653/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (69374410077/10000000000) := iadd (15860871653/5000000000) (69374410077/10000000000) (iadd (3802743589/1000000000) (72140866131/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16795621353/5000000000) (70801725261/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-1742941169/10000000000) (-47945417/625000000) hM hI6 (by norm_num)
  have f3 := icmul (-1081588533/625000000) (-7303812567/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (3060374657/625000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (44925041479/5000000000) := isub (3060374657/625000000) (44925041479/5000000000) (isub (17179184689/5000000000) (7254466643/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (57634501/5000000000) (328421489/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-18820767129/5000000000) (-787917801/250000000) hT hi6 (by norm_num)
  have hY := iadd (-4690783157/1250000000) (-31188290551/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1714462803/1250000000) (-2984386511/5000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (608651047/10000000000) (450661889/5000000000) hM hi6 (by norm_num)
  have hYI := isub (-7308513101/5000000000) (-6577424069/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-852786331177/5000000000) (-838764953613/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4971/1024) (3341/512) hT h2s (by norm_num)
  have g1 := imul_nx (3867343973/500000000) (89623474071/5000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-18820767129/10000000000) (-2363753403/2000000000) hwi hi6 (by norm_num)
  have hZ := iadd (58526112331/10000000000) (167428181127/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1714462803/2500000000) (-2238289883/10000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (40841213393/1000000000) (491927422347/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-498785273559/10000000000) (-410650423813/10000000000) g3 g4 (by norm_num)
  have hPR2 : (12032187813/2500000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (9046293411/1000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (22663566651/5000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (91455117951/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12032187813/2500000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (22663566651/5000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (11/16) (3/4) (3341/256) (2447435/8388608) (12032187813/2500000000) (22663566651/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3341/256) ≤ t) (h4 : t ≤ (421/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3341/256) ≤ t ∧ t ≤ (421/32) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (1157902365123832887/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145907481508055557/16000000000000000) := imul_nn (1157902365123832887/128000000000000000) (145907481508055557/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2896795/1048576) (2973797/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5733/2048) (38501/1048576) (by norm_num) hx2
  have hc2r : (-596447919/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9290345963/10000000000) := cos_encl2 _ (5733/2048) (isub (-596447919/625000000) (-9290345963/10000000000) (imul_py (-588745703/625000000) (-9413581419/10000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-962777/78125000) (962777/78125000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3008183723/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (115693663/312500000) := sin_encl2 _ (5733/2048) (iadd (3008183723/10000000000) (115693663/312500000) (imul_nn (3354059247/10000000000) (839080423/2500000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-86468881/2500000000) (86468881/2500000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-596447919/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9290345963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3008183723/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (115693663/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6187979359/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5768643039/10000000000) := imul_px (-6187979359/10000000000) (-5768643039/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (933933901/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2400578411/10000000000) := imul_nn (933933901/5000000000) (2400578411/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3812020641/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4231356961/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (933933901/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2400578411/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3r : (1835231828218520849/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (462515773529648579/32000000000000000) := imul_nn (1835231828218520849/128000000000000000) (462515773529648579/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1856979/1048576) (1978925/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1873/1024) (60973/1048576) (by norm_num) hx3
  have hc3r : (-6233233/20000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1987912551/10000000000) := cos_encl2 _ (1873/1024) (isub (-6233233/20000000) (-1987912551/10000000000) (imul_py (-2554423803/10000000000) (-79690789/312500000) pt70.1 hd3.1 (by norm_num)) (imul_px (-562192697/10000000000) (562192697/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4751680947/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454194607/2500000000) := sin_encl2 _ (1873/1024) (iadd (4751680947/5000000000) (2454194607/2500000000) (imul_nn (9651897511/10000000000) (9668242811/10000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-148535617/10000000000) (148535617/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6233233/20000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1987912551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4751680947/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2454194607/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-392123341/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-116757907/1250000000) := imul_px (-392123341/2500000000) (-116757907/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2232678987/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (61755881/125000000) := imul_nn (2232678987/5000000000) (61755881/125000000) hp3 hs3 (by norm_num)
  have hS3 : (2243527277/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (659458741/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (395826611/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7341048891/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp53 rp54 h1 h2
  have hx4r : (2315804730249219339/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (29181496301592419/1600000000000000) := imul_nn (2315804730249219339/128000000000000000) (29181496301592419/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1448569/262144) (1486983/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (11467/2048) (19207/262144) (by norm_num) hx4
  have hc4r : (7266283659/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8213128869/10000000000) := cos_encl2 _ (11467/2048) (isub (7266283659/10000000000) (8213128869/10000000000) (imul_nn (7729304979/10000000000) (7750107549/10000000000) pt71.1 hd4.1 (by norm_num)) (imul_nx (-11575533/250000000) (11575533/250000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3443661109/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-45877409/80000000) := sin_encl2 _ (11467/2048) (iadd (-3443661109/5000000000) (-45877409/80000000) (imul_py (-6319480437/10000000000) (-3151258953/5000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-567841781/10000000000) (567841781/10000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (7266283659/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8213128869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3443661109/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-45877409/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (175095903/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3453196587/10000000000) := imul_nn (175095903/625000000) (3453196587/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2895763351/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-552754801/2500000000) := imul_px (-2895763351/10000000000) (-552754801/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (201802469/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1687622573/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (137498497/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5130029687/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5r : (5377132065439210947/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (67757336113513079/3200000000000000) := imul_nn (5377132065439210947/256000000000000000) (67757336113513079/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1129769/524288) (1218775/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4587/2048) (44503/524288) (by norm_num) hx5
  have hc5r : (-6867506993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5513400397/10000000000) := cos_encl2 _ (4587/2048) (isub (-6867506993/10000000000) (-5513400397/10000000000) (imul_py (-3100812247/5000000000) (-386205181/625000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-665882499/10000000000) (665882499/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7290062313/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8371144991/10000000000) := sin_encl2 _ (4587/2048) (iadd (7290062313/10000000000) (8371144991/10000000000) (imul_nn (7816473169/10000000000) (1568946827/2000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-65801357/1250000000) (65801357/1250000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-6867506993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5513400397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7290062313/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8371144991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1255778527/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-227922663/1250000000) := imul_px (-1255778527/5000000000) (-227922663/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2410955557/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3061461499/10000000000) := imul_nn (2410955557/10000000000) (3061461499/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2533504671/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1231777247/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2924208991/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4095745593/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp57 rp58 h1 h2
  have hx6r : (5986268386687811261/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (150866147309077169/6400000000000000) := imul_nn (5986268386687811261/256000000000000000) (150866147309077169/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4754561/1048576) (4952959/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1185/256) (99199/1048576) (by norm_num) hx6
  have hc6r : (-355319721/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (28153543/2500000000) := cos_encl2 _ (1185/256) (isub (-355319721/2000000000) (28153543/2500000000) (imul_py (-833857939/10000000000) (-415063247/5000000000) pt73.1 hd6.1 (by norm_num)) (imul_nx (-471370333/5000000000) (471370333/5000000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2008811863/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2460423547/2500000000) := sin_encl2 _ (1185/256) (iadd (-2008811863/2000000000) (-2460423547/2500000000) (imul_py (-9965173403/10000000000) (-99205801/100000000) pt73.2 hd6.1 (by norm_num)) (imul_nx (-9860739/1250000000) (9860739/1250000000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-355319721/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (28153543/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2008811863/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2460423547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-289877817/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3674927/1000000000) := imul_px (-289877817/5000000000) (3674927/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3277667761/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-574276023/2000000000) := imul_px (-3277667761/10000000000) (-574276023/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1953749037/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2481929129/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2570750221/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5320111071/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp75 rp76 h1 h2
  have hx7r : (6501285807990680239/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (204807043188165471/8000000000000000) := imul_nn (6501285807990680239/256000000000000000) (204807043188165471/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (137837/524288) (245651/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (749/2048) (53907/524288) (by norm_num) hx7
  have hc7r : (1115198127/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (242659073/250000000) := cos_encl2 _ (749/2048) (isub (1115198127/1250000000) (242659073/250000000) (imul_nn (9289292279/10000000000) (9338655657/10000000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-367707263/10000000000) (367707263/10000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (324642927/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4536437887/10000000000) := sin_encl2 _ (749/2048) (iadd (324642927/1250000000) (4536437887/10000000000) (imul_nn (3557338787/10000000000) (894060629/2500000000) pt74.2 hd7.1 (by norm_num)) (imul_px (-960195371/10000000000) (960195371/10000000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1115198127/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (242659073/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (324642927/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4536437887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (58529779/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (359567533/1250000000) := imul_nn (58529779/250000000) (359567533/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (8519239/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1344401229/10000000000) := imul_nn (8519239/125000000) (1344401229/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4294940197/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3920199261/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3252289341/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (66645123/100000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1470074723/5000000000) (-1342168811/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (42444916751/10000000000) (87679989947/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (409708453/250000000) (2516972731/1250000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (2235724217/400000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (13309200373/1250000000) := iadd (2235724217/400000000) (13309200373/1250000000) (iadd (7900953461/2000000000) (5396113821/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (437908789/78125000) (6446890191/625000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2499192113/10000000000) (-1016340419/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (59634673/125000000) (9410808603/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (5957232101/1250000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (100878661329/10000000000) := isub (5957232101/1250000000) (100878661329/10000000000) (isub (57068665411/10000000000) (105649435169/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1078702599/10000000000) (-731622237/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (555913623/625000000) (1768727867/1000000000) hT hi7 (by norm_num)
  have hY := iadd (7815915369/10000000000) (16955656433/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (30554373693/10000000000) (37844482849/10000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-504150461/10000000000) (-8519239/400000000) hM hi7 (by norm_num)
  have hYI := isub (7691838667/2500000000) (3834863331/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-177505/1024) (-1705182037353/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3341/1024) (1263/256) hT h2s (by norm_num)
  have g1 := imul_py (-49863308551/1000000000) (-99803927801/2500000000) hw hr7 (by norm_num)
  have g2 := imul_nn (555913623/2500000000) (6632729501/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-248204715509/5000000000) (-392582981703/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7638593423/10000000000) (14191681069/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-29130607929/1250000000) (-116214826517/10000000000) hw hi7 (by norm_num)
  have hZI := isub (6192670997/500000000) (247236544501/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10376410281/2500000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (783136307/80000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7489496407/2500000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (2763696131/312500000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10376410281/2500000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7489496407/2500000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (5/8) (11/16) (421/32) (4972031/16777216) (10376410281/2500000000) (7489496407/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3341/256) ≤ t) (h4 : t ≤ (421/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3341/256) ≤ t ∧ t ≤ (421/32) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2r : (1157902365123832887/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145907481508055557/16000000000000000) := imul_nn (1157902365123832887/128000000000000000) (145907481508055557/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2896795/1048576) (2973797/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5733/2048) (38501/1048576) (by norm_num) hx2
  have hc2r : (-596447919/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9290345963/10000000000) := cos_encl2 _ (5733/2048) (isub (-596447919/625000000) (-9290345963/10000000000) (imul_py (-588745703/625000000) (-9413581419/10000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-962777/78125000) (962777/78125000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3008183723/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (115693663/312500000) := sin_encl2 _ (5733/2048) (iadd (3008183723/10000000000) (115693663/312500000) (imul_nn (3354059247/10000000000) (839080423/2500000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-86468881/2500000000) (86468881/2500000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-596447919/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9290345963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3008183723/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (115693663/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2962814777/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1381017869/2500000000) := imul_px (-2962814777/5000000000) (-1381017869/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (1788676327/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2298801847/10000000000) := imul_nn (1788676327/10000000000) (2298801847/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2037185223/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1118982131/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1788676327/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2298801847/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3r : (1835231828218520849/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (462515773529648579/32000000000000000) := imul_nn (1835231828218520849/128000000000000000) (462515773529648579/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1856979/1048576) (1978925/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1873/1024) (60973/1048576) (by norm_num) hx3
  have hc3r : (-6233233/20000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1987912551/10000000000) := cos_encl2 _ (1873/1024) (isub (-6233233/20000000) (-1987912551/10000000000) (imul_py (-2554423803/10000000000) (-79690789/312500000) pt70.1 hd3.1 (by norm_num)) (imul_px (-562192697/10000000000) (562192697/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4751680947/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454194607/2500000000) := sin_encl2 _ (1873/1024) (iadd (4751680947/5000000000) (2454194607/2500000000) (imul_nn (9651897511/10000000000) (9668242811/10000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-148535617/10000000000) (148535617/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6233233/20000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1987912551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4751680947/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2454194607/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1464409893/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-43603987/500000000) := imul_px (-1464409893/10000000000) (-43603987/500000000) hp3 hc3 (by norm_num)
  have hi3 : (2084520611/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4612626367/10000000000) := imul_nn (2084520611/5000000000) (4612626367/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2609960553/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (225240549/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5957717549/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3455714107/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp63 rp64 h1 h2
  have hx4r : (2315804730249219339/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (29181496301592419/1600000000000000) := imul_nn (2315804730249219339/128000000000000000) (29181496301592419/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1448569/262144) (1486983/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (11467/2048) (19207/262144) (by norm_num) hx4
  have hc4r : (7266283659/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8213128869/10000000000) := cos_encl2 _ (11467/2048) (isub (7266283659/10000000000) (8213128869/10000000000) (imul_nn (7729304979/10000000000) (7750107549/10000000000) pt71.1 hd4.1 (by norm_num)) (imul_nx (-11575533/250000000) (11575533/250000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3443661109/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-45877409/80000000) := sin_encl2 _ (11467/2048) (iadd (-3443661109/5000000000) (-45877409/80000000) (imul_py (-6319480437/10000000000) (-3151258953/5000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-567841781/10000000000) (567841781/10000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (7266283659/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8213128869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3443661109/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-45877409/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2569018097/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (791648879/2500000000) := imul_nn (2569018097/10000000000) (791648879/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-2655426939/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1013756649/5000000000) := imul_px (-2655426939/10000000000) (-1013756649/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (103579573/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (67704443/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (330229061/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1220978729/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5r : (5377132065439210947/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (67757336113513079/3200000000000000) := imul_nn (5377132065439210947/256000000000000000) (67757336113513079/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1129769/524288) (1218775/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4587/2048) (44503/524288) (by norm_num) hx5
  have hc5r : (-6867506993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5513400397/10000000000) := cos_encl2 _ (4587/2048) (isub (-6867506993/10000000000) (-5513400397/10000000000) (imul_py (-3100812247/5000000000) (-386205181/625000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-665882499/10000000000) (665882499/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7290062313/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8371144991/10000000000) := sin_encl2 _ (4587/2048) (iadd (7290062313/10000000000) (8371144991/10000000000) (imul_nn (7816473169/10000000000) (1568946827/2000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-65801357/1250000000) (65801357/1250000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-6867506993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5513400397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7290062313/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8371144991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-70975341/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1648890359/10000000000) := imul_px (-70975341/312500000) (-1648890359/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2180235899/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1384245831/5000000000) := imul_nn (2180235899/10000000000) (1384245831/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1453883869/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5121553941/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5482526509/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3826203289/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (5986268386687811261/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (150866147309077169/6400000000000000) := imul_nn (5986268386687811261/256000000000000000) (150866147309077169/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4754561/1048576) (4952959/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1185/256) (99199/1048576) (by norm_num) hx6
  have hc6r : (-355319721/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (28153543/2500000000) := cos_encl2 _ (1185/256) (isub (-355319721/2000000000) (28153543/2500000000) (imul_py (-833857939/10000000000) (-415063247/5000000000) pt73.1 hd6.1 (by norm_num)) (imul_nx (-471370333/5000000000) (471370333/5000000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2008811863/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2460423547/2500000000) := sin_encl2 _ (1185/256) (iadd (-2008811863/2000000000) (-2460423547/2500000000) (imul_py (-9965173403/10000000000) (-99205801/100000000) pt73.2 hd6.1 (by norm_num)) (imul_nx (-9860739/1250000000) (9860739/1250000000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-355319721/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (28153543/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2008811863/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2460423547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-259167529/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (8213993/2500000000) := imul_px (-259167529/5000000000) (8213993/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2930424489/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-513435813/2000000000) := imul_px (-2930424489/10000000000) (-513435813/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (59735817/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5154409913/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (127605101/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5085227513/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-805376549/5000000000) (-59735817/1000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (3330692519/1000000000) (16725631117/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (-777502587/2500000000) (24641979/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1786635109/625000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (6650230213/1000000000) := iadd (1786635109/625000000) (6650230213/1000000000) (iadd (7924043023/2500000000) (33152583149/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15591981609/5000000000) (33906352709/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-794566799/5000000000) (-127605101/2000000000) hM hI6 (by norm_num)
  have f3 := icmul (-8791273467/5000000000) (-1540307439/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (47225063113/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1739687719/200000000) := isub (47225063113/10000000000) (1739687719/200000000) (isub (31821988723/10000000000) (8675229877/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-2566873/2500000000) (80989853/5000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-602396831/156250000) (-16751846203/5000000000) hT hi6 (by norm_num)
  have hY := iadd (-9640916169/2500000000) (-333417127/100000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6819345607/10000000000) (216130691/5000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (320897383/5000000000) (915757653/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-386755163/500000000) (-26191673/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-177481/1024) (-1704947662353/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (48940429687/10000000000) (421/64) hT h2s (by norm_num)
  have g1 := imul_nx (-5694639421/10000000000) (89838500419/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-602396831/312500000) (-3140971163/2500000000) hwi hi6 (by norm_num)
  have hZ := iadd (-24971338013/10000000000) (77274615767/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-852418201/2500000000) (216130691/10000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (437690594571/10000000000) (253952474967/5000000000) hw hi6 (by norm_num)
  have hZI := isub (-255657311369/5000000000) (-10936861597/250000000) g3 g4 (by norm_num)
  have hPR2 : (22455096977/5000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (86857393021/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20114118911/5000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (132462349/15625000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22455096977/5000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20114118911/5000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (11/16) (3/4) (421/32) (2447435/8388608) (22455096977/5000000000) (20114118911/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (815/64) ≤ t) (h4 : t ≤ (1657/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (815/64) ≤ t ∧ t ≤ (1657/128) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (56491495215559641/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (574272439094650969/64000000000000000) := imul_nn (56491495215559641/6400000000000000) (574272439094650969/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (666783/262144) (705121/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5359/2048) (19169/262144) (by norm_num) hx2
  have hc2r : (-9020212711/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8264197923/10000000000) := cos_encl2 _ (5359/2048) (isub (-9020212711/10000000000) (-8264197923/10000000000) (imul_py (-4326886743/5000000000) (-2157659287/2500000000) pt77.1 hd2.1 (by norm_num)) (imul_px (-14657569/400000000) (14657569/400000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2182506101/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1411001457/2500000000) := sin_encl2 _ (5359/2048) (iadd (2182506101/5000000000) (1411001457/2500000000) (imul_nn (999562029/2000000000) (1002241577/2000000000) pt77.2 hd2.1 (by norm_num)) (imul_nx (-632797943/10000000000) (632797943/10000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9020212711/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8264197923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2182506101/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1411001457/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-536345201/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-901216889/2000000000) := imul_px (-536345201/1000000000) (-901216889/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2380039027/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1677973423/5000000000) := imul_nn (2380039027/10000000000) (1677973423/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (463654799/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1098783111/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2380039027/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1677973423/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (89536901526375007/6400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1820400562324531343/128000000000000000) := imul_nn (89536901526375007/6400000000000000) (1820400562324531343/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (746371/524288) (867965/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3153/2048) (60797/524288) (by norm_num) hx3
  have hc3r : (-848740571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (735724679/5000000000) := cos_encl2 _ (3153/2048) (isub (-848740571/10000000000) (735724679/5000000000) (imul_nn (310304169/10000000000) (156202309/5000000000) pt80.1 hd3.1 (by norm_num)) (imul_px (-57952237/500000000) (57952237/500000000) pt80.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9891690163/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10031345753/10000000000) := sin_encl2 _ (3153/2048) (iadd (9891690163/10000000000) (10031345753/10000000000) (imul_nn (9927916939/10000000000) (9995118977/10000000000) pt80.2 hd3.1 (by norm_num)) (imul_px (-4528347/1250000000) (4528347/1250000000) pt80.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-848740571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (735724679/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9891690163/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (10031345753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-46541909/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (322756161/5000000000) := imul_px (-46541909/1250000000) (322756161/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (945647437/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1100166521/2500000000) := imul_nn (945647437/2500000000) (1100166521/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (2132106359/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6139427877/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (246505151/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (775661293/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (112982990431195077/6400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (114854487818856623/6400000000000000) := imul_nn (112982990431195077/6400000000000000) (114854487818856623/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (666783/131072) (705121/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (5359/1024) (19169/131072) (by norm_num) hx4
  have hc4r : (3655895183/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (249839677/400000000) := cos_encl2 _ (5359/1024) (isub (3655895183/10000000000) (249839677/400000000) (imul_nn (615541/1250000) (1244389777/2500000000) pt83.1 hd4.1 (by norm_num)) (imul_nx (-1268432817/10000000000) (1268432817/10000000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2350282243/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3926230701/5000000000) := sin_encl2 _ (5359/1024) (iadd (-2350282243/2500000000) (-3926230701/5000000000) (imul_py (-1734634317/2000000000) (-8580418789/10000000000) pt83.2 hd4.1 (by norm_num)) (imul_px (-727957387/10000000000) (727957387/10000000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3655895183/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (249839677/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2350282243/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3926230701/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (108690367/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (552073129/2500000000) := imul_nn (108690367/1000000000) (552073129/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-12983603/39062500) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2334549731/10000000000) := imul_px (-12983603/39062500) (-2334549731/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1337779097/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8347720393/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2838826407/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5422063199/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (262338379726606221/12800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (266683862090477843/12800000000000000) := imul_nn (262338379726606221/12800000000000000) (266683862090477843/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1725565/1048576) (2081667/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1859/1024) (178051/1048576) (by norm_num) hx5
  have hc5r : (-1017369029/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739619459/10000000000) := cos_encl2 _ (1859/1024) (isub (-1017369029/2500000000) (-739619459/10000000000) (imul_py (-2422006181/10000000000) (-1193544697/5000000000) pt86.1 hd5.1 (by norm_num)) (imul_px (-329493987/2000000000) (329493987/2000000000) pt86.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2287781601/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10113525011/10000000000) := sin_encl2 _ (1859/1024) (iadd (2287781601/2500000000) (10113525011/10000000000) (imul_nn (956238951/1000000000) (1940452381/2000000000) pt86.2 hd5.1 (by norm_num)) (imul_nx (-205631553/5000000000) (205631553/5000000000) pt86.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1017369029/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-739619459/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2287781601/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10113525011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-60852887/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-180887817/10000000000) := imul_px (-60852887/500000000) (-180887817/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (559519921/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1512325363/5000000000) := imul_nn (559519921/2500000000) (1512325363/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (516757331/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (127606759/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5076906091/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (337868557/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6r : (292056793484020723/12800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (593789088102472373/25600000000000000) := imul_nn (292056793484020723/12800000000000000) (593789088102472373/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2079937/524288) (2278207/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (133/32) (99135/524288) (by norm_num) hx6
  have hc6r : (-3442504099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-357883899/1000000000) := cos_encl2 _ (133/32) (isub (-3442504099/5000000000) (-357883899/1000000000) (imul_py (-2639554891/5000000000) (-2592368703/5000000000) pt89.1 hd6.1 (by norm_num)) (imul_nx (-100368651/625000000) (100368651/625000000) pt89.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-474559881/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-114733921/156250000) := sin_encl2 _ (133/32) (iadd (-474559881/500000000) (-114733921/156250000) (imul_py (-8492997111/10000000000) (-8341171453/10000000000) pt89.2 hd6.1 (by norm_num)) (imul_nx (-998200509/10000000000) (998200509/10000000000) pt89.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-3442504099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-357883899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-474559881/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-114733921/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-112246103/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-373103613/5000000000) := imul_px (-112246103/625000000) (-373103613/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1237877911/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-306209807/2000000000) := imul_px (-1237877911/5000000000) (-306209807/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2338121/10000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (148412507/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2601150269/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (691566489/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-927578169/5000000000) (-2338121/80000000) hM hS6 (by norm_num)
  have e2 := imul_nn (8281005739/2500000000) (89525443147/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-336738309/312500000) (-1119310839/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (2049324073/1000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (42377967333/5000000000) := iadd (2049324073/1000000000) (42377967333/5000000000) (iadd (15634433309/5000000000) (44616589011/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (29774509609/10000000000) (48031157051/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-1728916223/10000000000) (-325143783/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (-3713633733/2500000000) (-918629421/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (19642973801/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (112645765257/10000000000) := isub (19642973801/5000000000) (112645765257/10000000000) (isub (1881228337/625000000) (3911649213/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (93275903/10000000000) (112246103/2500000000) hM hr6 (by norm_num)
  have u2 := imul_px (-3204943279/1000000000) (-3899390511/2000000000) hT hi6 (by norm_num)
  have hY := iadd (-31956156887/10000000000) (-19047968143/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5812243521/2500000000) (-9502482643/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (191381129/10000000000) (154734739/2500000000) hM hi6 (by norm_num)
  have hYI := isub (-298348913/125000000) (-2423465943/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1677998657227/10000000000) (-811290283203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (815/128) (4971/512) hT h2s (by norm_num)
  have g1 := imul_nx (121078134341/10000000000) (301358096181/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-24037074593/10000000000) (-9748476277/10000000000) hwi hi6 (by norm_num)
  have hZ := iadd (24260264937/2500000000) (4556400311/156250000) g1 g2 (by norm_num)
  have g3 := imul_px (-17436730563/10000000000) (-4751241321/10000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (3105313013/125000000) (207715747247/5000000000) hw hi6 (by norm_num)
  have hZI := isub (-432868225057/10000000000) (-253176282361/10000000000) g3 g4 (by norm_num)
  have hPR2 : (31365017297/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (654900917/62500000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19060410403/5000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (60531692261/5000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (31365017297/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19060410403/5000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (3/4) (7/8) (1657/128) (547037/2097152) (31365017297/10000000000) (19060410403/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

end RB2_H_c4
end EM

#print axioms EM.RB2_H_c4.tile0
#print axioms EM.RB2_H_c4.tile1
#print axioms EM.RB2_H_c4.tile2
#print axioms EM.RB2_H_c4.tile3
#print axioms EM.RB2_H_c4.tile4
#print axioms EM.RB2_H_c4.tile5
#print axioms EM.RB2_H_c4.tile6
#print axioms EM.RB2_H_c4.tile7
#print axioms EM.RB2_H_c4.tile8
#print axioms EM.RB2_H_c4.tile9
