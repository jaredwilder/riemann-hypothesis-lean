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
namespace RB2_H_c42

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

theorem pt0 : ((-9783414687/10000000000) ≤ Real.cos (6861/2048) ∧ Real.cos (6861/2048) ≤ (-4891707343/5000000000)) ∧ ((-2069975139/10000000000) ≤ Real.sin (6861/2048) ∧ Real.sin (6861/2048) ≤ (-1034987569/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4524941269/5000000000) ≤ Real.cos (2767/1024) ∧ Real.cos (2767/1024) ≤ (-9049882537/10000000000)) ∧ ((531795691/1250000000) ≤ Real.sin (2767/1024) ∧ Real.sin (2767/1024) ≤ (4254365529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9143112751/10000000000) ≤ Real.cos (427/1024) ∧ Real.cos (427/1024) ≤ (571444547/625000000)) ∧ ((4050122123/10000000000) ≤ Real.sin (427/1024) ∧ Real.sin (427/1024) ≤ (1012530531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((486725923/500000000) ≤ Real.cos (12395/2048) ∧ Real.cos (12395/2048) ≤ (9734518461/10000000000)) ∧ ((-457783807/2000000000) ≤ Real.sin (12395/2048) ∧ Real.sin (12395/2048) ≤ (-1144459517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-417255371/1250000000) ≤ Real.cos (1957/1024) ∧ Real.cos (1957/1024) ≤ (-3338042967/10000000000)) ∧ ((1885284797/2000000000) ≤ Real.sin (1957/1024) ∧ Real.sin (1957/1024) ≤ (4713211993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8106721147/10000000000) ≤ Real.cos (7715/2048) ∧ Real.cos (7715/2048) ≤ (-4053360573/5000000000)) ∧ ((-1171000807/2000000000) ≤ Real.sin (7715/2048) ∧ Real.sin (7715/2048) ≤ (-2927502017/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1275262823/2000000000) ≤ Real.cos (11067/2048) ∧ Real.cos (11067/2048) ≤ (1594078529/2500000000)) ∧ ((-1540683203/2000000000) ≤ Real.sin (11067/2048) ∧ Real.sin (11067/2048) ≤ (-3851708007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1667467311/2000000000) ≤ Real.cos (599/1024) ∧ Real.cos (599/1024) ≤ (2084334139/2500000000)) ∧ ((110433363/200000000) ≤ Real.sin (599/1024) ∧ Real.sin (599/1024) ≤ (5521668151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-3324231153/10000000000) ≤ Real.cos (3911/2048) ∧ Real.cos (3911/2048) ≤ (-207764447/625000000)) ∧ ((9431303581/10000000000) ≤ Real.sin (3911/2048) ∧ Real.sin (3911/2048) ≤ (4715651791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9997368827/10000000000) ≤ Real.cos (6387/2048) ∧ Real.cos (6387/2048) ≤ (-4998684413/5000000000)) ∧ ((114691489/5000000000) ≤ Real.sin (6387/2048) ∧ Real.sin (6387/2048) ≤ (229382979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1304248047/2500000000) ≤ Real.cos (10775/2048) ∧ Real.cos (10775/2048) ≤ (5216992189/10000000000)) ∧ ((-8531294891/10000000000) ≤ Real.sin (10775/2048) ∧ Real.sin (10775/2048) ≤ (-853129489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1679825539/2500000000) ≤ Real.cos (427/512) ∧ Real.cos (427/512) ≤ (6719302157/10000000000)) ∧ ((3703072323/5000000000) ≤ Real.sin (427/512) ∧ Real.sin (427/512) ≤ (7406144647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-526388777/5000000000) ≤ Real.cos (3433/2048) ∧ Real.cos (3433/2048) ≤ (-1052777553/10000000000)) ∧ ((9944428561/10000000000) ≤ Real.sin (3433/2048) ∧ Real.sin (3433/2048) ≤ (4972214281/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-7832689711/10000000000) ≤ Real.cos (1265/512) ∧ Real.cos (1265/512) ≤ (-783268971/1000000000)) ∧ ((621682973/1000000000) ≤ Real.sin (1265/512) ∧ Real.sin (1265/512) ≤ (6216829731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 71 128 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 70 128 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9967555653/10000000000) ≤ Real.cos (6599/2048) ∧ Real.cos (6599/2048) ≤ (-2491888913/2500000000)) ∧ ((-804881559/10000000000) ≤ Real.sin (6599/2048) ∧ Real.sin (6599/2048) ≤ (-402440779/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 71 128 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 70 128 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 71 128 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 70 128 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-4887111839/5000000000) ≤ Real.cos (3435/1024) ∧ Real.cos (3435/1024) ≤ (-9774223677/10000000000)) ∧ ((-1056474267/5000000000) ≤ Real.sin (3435/1024) ∧ Real.sin (3435/1024) ≤ (-2112948533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((1138143181/1250000000) ≤ Real.cos (873/2048) ∧ Real.cos (873/2048) ≤ (9105145449/10000000000)) ∧ ((4134770413/10000000000) ≤ Real.sin (873/2048) ∧ Real.sin (873/2048) ≤ (2067385207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-4629819707/5000000000) ≤ Real.cos (7227/2048) ∧ Real.cos (7227/2048) ≤ (-9259639413/10000000000)) ∧ ((-3776119429/10000000000) ≤ Real.sin (7227/2048) ∧ Real.sin (7227/2048) ≤ (-944029857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((9760672707/10000000000) ≤ Real.cos (12419/2048) ∧ Real.cos (12419/2048) ≤ (2440168177/2500000000)) ∧ ((-543672023/2500000000) ≤ Real.sin (12419/2048) ∧ Real.sin (12419/2048) ≤ (-2174688091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-1605183423/2000000000) ≤ Real.cos (7743/2048) ∧ Real.cos (7743/2048) ≤ (-4012958557/5000000000)) ∧ ((-298264373/500000000) ≤ Real.sin (7743/2048) ∧ Real.sin (7743/2048) ≤ (-5965287459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((1622117249/2500000000) ≤ Real.cos (11097/2048) ∧ Real.cos (11097/2048) ≤ (6488468997/10000000000)) ∧ ((-1521837969/2000000000) ≤ Real.sin (11097/2048) ∧ Real.sin (11097/2048) ≤ (-1902297461/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((8252804701/10000000000) ≤ Real.cos (1229/2048) ∧ Real.cos (1229/2048) ≤ (4126402351/5000000000)) ∧ ((2823615349/5000000000) ≤ Real.sin (1229/2048) ∧ Real.sin (1229/2048) ≤ (5647230699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-1735591747/5000000000) ≤ Real.cos (3943/2048) ∧ Real.cos (3943/2048) ≤ (-3471183493/10000000000)) ∧ ((2344553331/2500000000) ≤ Real.sin (3943/2048) ∧ Real.sin (3943/2048) ≤ (375128533/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-9999799103/10000000000) ≤ Real.cos (6421/2048) ∧ Real.cos (6421/2048) ≤ (-4999899551/5000000000)) ∧ ((7923381/1250000000) ≤ Real.sin (6421/2048) ∧ Real.sin (6421/2048) ≤ (63387049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-4478346641/10000000000) ≤ Real.cos (2175/512) ∧ Real.cos (2175/512) ≤ (-55979333/125000000)) ∧ ((-8941163871/10000000000) ≤ Real.sin (2175/512) ∧ Real.sin (2175/512) ≤ (-894116387/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((4994849723/5000000000) ≤ Real.cos (12775/2048) ∧ Real.cos (12775/2048) ≤ (9989699447/10000000000)) ∧ ((-453767519/10000000000) ≤ Real.sin (12775/2048) ∧ Real.sin (12775/2048) ≤ (-226883759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((6584410473/10000000000) ≤ Real.cos (1745/2048) ∧ Real.cos (1745/2048) ≤ (3292205237/5000000000)) ∧ ((3763161527/5000000000) ≤ Real.sin (1745/2048) ∧ Real.sin (1745/2048) ≤ (1505264611/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-124194667/1000000000) ≤ Real.cos (217/128) ∧ Real.cos (217/128) ≤ (-1241946669/10000000000)) ∧ ((62016117/62500000) ≤ Real.sin (217/128) ∧ Real.sin (217/128) ≤ (9922578721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-7949649291/10000000000) ≤ Real.cos (5099/2048) ∧ Real.cos (5099/2048) ≤ (-794964929/1000000000)) ∧ ((3033276947/5000000000) ≤ Real.sin (5099/2048) ∧ Real.sin (5099/2048) ≤ (1213310779/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-9949935209/10000000000) ≤ Real.cos (6639/2048) ∧ Real.cos (6639/2048) ≤ (-1243741901/1250000000)) ∧ ((-999394489/10000000000) ≤ Real.sin (6639/2048) ∧ Real.sin (6639/2048) ≤ (-124924311/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-6873245129/10000000000) ≤ Real.cos (8099/2048) ∧ Real.cos (8099/2048) ≤ (-859155641/1250000000)) ∧ ((-7263504761/10000000000) ≤ Real.sin (8099/2048) ∧ Real.sin (8099/2048) ≤ (-181587619/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-790057763/10000000000) ≤ Real.cos (9489/2048) ∧ Real.cos (9489/2048) ≤ (-395028881/5000000000)) ∧ ((-9968741583/10000000000) ≤ Real.sin (9489/2048) ∧ Real.sin (9489/2048) ≤ (-4984370791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (71/128) 71 128 (3099567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((21:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (793545/4194304) :=
  rpow_hi 21 (by norm_num) (35/64) 70 128 (793545/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 72 128 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 71 128 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 72 128 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 71 128 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 72 128 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 71 128 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 72 128 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 71 128 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 72 128 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((20:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1592301/8388608) :=
  rpow_hi 20 (by norm_num) (71/128) 71 128 (1592301/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-976379007/1000000000) ≤ Real.cos (215/64) ∧ Real.cos (215/64) ≤ (-9763790069/10000000000)) ∧ ((-1080324429/5000000000) ≤ Real.sin (215/64) ∧ Real.sin (215/64) ≤ (-2160648857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-364368629/400000000) ≤ Real.cos (5563/2048) ∧ Real.cos (5563/2048) ≤ (-2277303931/2500000000)) ∧ ((2062897773/5000000000) ≤ Real.sin (5563/2048) ∧ Real.sin (5563/2048) ≤ (4125795547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((9068453487/10000000000) ≤ Real.cos (891/2048) ∧ Real.cos (891/2048) ≤ (566778343/625000000)) ∧ ((33717083/80000000) ≤ Real.sin (891/2048) ∧ Real.sin (891/2048) ≤ (263414711/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-115231777/125000000) ≤ Real.cos (7249/2048) ∧ Real.cos (7249/2048) ≤ (-9218542159/10000000000)) ∧ ((-3875368429/10000000000) ≤ Real.sin (7249/2048) ∧ Real.sin (7249/2048) ≤ (-968842107/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((1957097309/2000000000) ≤ Real.cos (12443/2048) ∧ Real.cos (12443/2048) ≤ (4892743273/5000000000)) ∧ ((-257519813/1250000000) ≤ Real.sin (12443/2048) ∧ Real.sin (12443/2048) ≤ (-2060158503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-3580843571/10000000000) ≤ Real.cos (3967/2048) ∧ Real.cos (3967/2048) ≤ (-358084357/1000000000)) ∧ ((466844619/500000000) ≤ Real.sin (3967/2048) ∧ Real.sin (3967/2048) ≤ (9336892381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-79436129/100000000) ≤ Real.cos (7771/2048) ∧ Real.cos (7771/2048) ≤ (-7943612899/10000000000)) ∧ ((-607445587/1000000000) ≤ Real.sin (7771/2048) ∧ Real.sin (7771/2048) ≤ (-6074455869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((6599231627/10000000000) ≤ Real.cos (11127/2048) ∧ Real.cos (11127/2048) ≤ (1649807907/2500000000)) ∧ ((-1878332737/2500000000) ≤ Real.sin (11127/2048) ∧ Real.sin (11127/2048) ≤ (-7513330947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((4083190999/5000000000) ≤ Real.cos (315/512) ∧ Real.cos (315/512) ≤ (8166381999/10000000000)) ∧ ((5771499377/10000000000) ≤ Real.sin (315/512) ∧ Real.sin (315/512) ≤ (2885749689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-14147813/39062500) ≤ Real.cos (497/256) ∧ Real.cos (497/256) ≤ (-3621840127/10000000000)) ∧ ((1864213229/2000000000) ≤ Real.sin (497/256) ∧ Real.sin (497/256) ≤ (4660533073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-4999736689/5000000000) ≤ Real.cos (6455/2048) ∧ Real.cos (6455/2048) ≤ (-9999473377/10000000000)) ∧ ((-102626351/10000000000) ≤ Real.sin (6455/2048) ∧ Real.sin (6455/2048) ≤ (-2052527/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-2162448511/5000000000) ≤ Real.cos (8735/2048) ∧ Real.cos (8735/2048) ≤ (-4324897021/10000000000)) ∧ ((-2254097183/2500000000) ≤ Real.sin (8735/2048) ∧ Real.sin (8735/2048) ≤ (-9016388731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((5509560857/10000000000) ≤ Real.cos (5423/1024) ∧ Real.cos (5423/1024) ≤ (2754780429/5000000000)) ∧ ((-2086335591/2500000000) ≤ Real.sin (5423/1024) ∧ Real.sin (5423/1024) ≤ (-8345342363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((9996266699/10000000000) ≤ Real.cos (3203/512) ∧ Real.cos (3203/512) ≤ (99962667/100000000)) ∧ ((-68306329/2500000000) ≤ Real.sin (3203/512) ∧ Real.sin (3203/512) ≤ (-54645063/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((6443636517/10000000000) ≤ Real.cos (1783/2048) ∧ Real.cos (1783/2048) ≤ (3221818259/5000000000)) ∧ ((59743689/78125000) ≤ Real.sin (1783/2048) ∧ Real.sin (1783/2048) ≤ (7647192193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-1425832673/10000000000) ≤ Real.cos (1755/1024) ∧ Real.cos (1755/1024) ≤ (-44557271/312500000)) ∧ ((1237228513/1250000000) ≤ Real.sin (1755/1024) ∧ Real.sin (1755/1024) ≤ (1979565621/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-8063726139/10000000000) ≤ Real.cos (2569/1024) ∧ Real.cos (2569/1024) ≤ (-4031863069/5000000000)) ∧ ((5914078183/10000000000) ≤ Real.sin (2569/1024) ∧ Real.sin (2569/1024) ≤ (739259773/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-9928519287/10000000000) ≤ Real.cos (6679/2048) ∧ Real.cos (6679/2048) ≤ (-4964259643/5000000000)) ∧ ((-1193526193/10000000000) ≤ Real.sin (6679/2048) ∧ Real.sin (6679/2048) ≤ (-74595387/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-840808199/1250000000) ≤ Real.cos (2035/512) ∧ Real.cos (2035/512) ≤ (-6726465591/10000000000)) ∧ ((-924954903/1250000000) ≤ Real.sin (2035/512) ∧ Real.sin (2035/512) ≤ (-7399639223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-147585811/2500000000) ≤ Real.cos (4765/1024) ∧ Real.cos (4765/1024) ≤ (-590343243/10000000000)) ∧ ((-1996511907/2000000000) ≤ Real.sin (4765/1024) ∧ Real.sin (4765/1024) ≤ (-4991279767/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((5546181407/10000000000) ≤ Real.cos (10855/2048) ∧ Real.cos (10855/2048) ≤ (173318169/312500000)) ∧ ((-4160524961/5000000000) ≤ Real.sin (10855/2048) ∧ Real.sin (10855/2048) ≤ (-8321049921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (71/128) 71 128 (3020609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((22:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1547223/8388608) :=
  rpow_hi 22 (by norm_num) (35/64) 70 128 (1547223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((9343947747/10000000000) ≤ Real.cos (6061/1024) ∧ Real.cos (6061/1024) ≤ (2335986937/2500000000)) ∧ ((-142495701/400000000) ≤ Real.sin (6061/1024) ∧ Real.sin (6061/1024) ≤ (-890598131/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (71/128) 71 128 (2947041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((23:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (94379/524288) :=
  rpow_hi 23 (by norm_num) (35/64) 70 128 (94379/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-9754200783/10000000000) ≤ Real.cos (6889/2048) ∧ Real.cos (6889/2048) ≤ (-4877100391/5000000000)) ∧ ((-2203535137/10000000000) ≤ Real.sin (6889/2048) ∧ Real.sin (6889/2048) ≤ (-68860473/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-9139189357/10000000000) ≤ Real.cos (2789/1024) ∧ Real.cos (2789/1024) ≤ (-2284797339/2500000000)) ∧ ((507370949/1250000000) ≤ Real.sin (2789/1024) ∧ Real.sin (2789/1024) ≤ (4058967593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((2257240793/2500000000) ≤ Real.cos (455/1024) ∧ Real.cos (455/1024) ≤ (9028963173/10000000000)) ∧ ((859716791/2000000000) ≤ Real.sin (455/1024) ∧ Real.sin (455/1024) ≤ (1074645989/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-1835664113/2000000000) ≤ Real.cos (3635/1024) ∧ Real.cos (3635/1024) ≤ (-2294580141/2500000000)) ∧ ((-992422277/2500000000) ≤ Real.sin (3635/1024) ∧ Real.sin (3635/1024) ≤ (-3969689107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((9808956567/10000000000) ≤ Real.cos (12467/2048) ∧ Real.cos (12467/2048) ≤ (1226119571/1250000000)) ∧ ((-972673/5000000) ≤ Real.sin (12467/2048) ∧ Real.sin (12467/2048) ≤ (-1945345999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-1849543297/5000000000) ≤ Real.cos (3993/2048) ∧ Real.cos (3993/2048) ≤ (-3699086593/10000000000)) ∧ ((1858136253/2000000000) ≤ Real.sin (3993/2048) ∧ Real.sin (3993/2048) ≤ (4645340633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-7859823887/10000000000) ≤ Real.cos (7799/2048) ∧ Real.cos (7799/2048) ≤ (-3929911943/5000000000)) ∧ ((-6182488859/10000000000) ≤ Real.sin (7799/2048) ∧ Real.sin (7799/2048) ≤ (-3091244429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((6704956417/10000000000) ≤ Real.cos (2789/512) ∧ Real.cos (2789/512) ≤ (3352478209/5000000000)) ∧ ((-7419134683/10000000000) ≤ Real.sin (2789/512) ∧ Real.sin (2789/512) ≤ (-3709567341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((8078088247/10000000000) ≤ Real.cos (1291/2048) ∧ Real.cos (1291/2048) ≤ (1009761031/1250000000)) ∧ ((5894445713/10000000000) ≤ Real.sin (1291/2048) ∧ Real.sin (1291/2048) ≤ (2947222857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-3013627/8000000) ≤ Real.cos (501/256) ∧ Real.cos (501/256) ≤ (-3767033749/10000000000)) ∧ ((9263339393/10000000000) ≤ Real.sin (501/256) ∧ Real.sin (501/256) ≤ (4631669697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-999652171/1000000000) ≤ Real.cos (811/256) ∧ Real.cos (811/256) ≤ (-9996521709/10000000000)) ∧ ((-263730383/10000000000) ≤ Real.sin (811/256) ∧ Real.sin (811/256) ≤ (-131865191/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-4170184293/10000000000) ≤ Real.cos (4385/1024) ∧ Real.cos (4385/1024) ≤ (-1042546073/2500000000)) ∧ ((-1817796061/2000000000) ≤ Real.sin (4385/1024) ∧ Real.sin (4385/1024) ≤ (-568061269/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((1131079519/2000000000) ≤ Real.cos (5441/1024) ∧ Real.cos (5441/1024) ≤ (1413849399/2500000000)) ∧ ((-8247210319/10000000000) ≤ Real.sin (5441/1024) ∧ Real.sin (5441/1024) ≤ (-4123605159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((1999904981/2000000000) ≤ Real.cos (803/128) ∧ Real.cos (803/128) ≤ (4999762453/5000000000)) ∧ ((-97476529/10000000000) ≤ Real.sin (803/128) ∧ Real.sin (803/128) ≤ (-6092283/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((1260887039/2000000000) ≤ Real.cos (455/512) ∧ Real.cos (455/512) ≤ (1576108799/2500000000)) ∧ ((1552470249/2000000000) ≤ Real.sin (455/512) ∧ Real.sin (455/512) ≤ (3881175623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-160922781/1000000000) ≤ Real.cos (887/512) ∧ Real.cos (887/512) ≤ (-1609227809/10000000000)) ∧ ((9869669997/10000000000) ≤ Real.sin (887/512) ∧ Real.sin (887/512) ≤ (4934834999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-817487889/1000000000) ≤ Real.cos (5177/2048) ∧ Real.cos (5177/2048) ≤ (-8174878889/10000000000)) ∧ ((2879728943/5000000000) ≤ Real.sin (5177/2048) ∧ Real.sin (5177/2048) ≤ (5759457887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-9903992221/10000000000) ≤ Real.cos (3359/1024) ∧ Real.cos (3359/1024) ≤ (-495199611/500000000)) ∧ ((-10799741/78125000) ≤ Real.sin (3359/1024) ∧ Real.sin (3359/1024) ≤ (-1382366847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-6580667647/10000000000) ≤ Real.cos (2045/512) ∧ Real.cos (2045/512) ≤ (-3290333823/5000000000)) ∧ ((-1882398957/2500000000) ≤ Real.sin (2045/512) ∧ Real.sin (2045/512) ≤ (-7529595827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-78078427/2000000000) ≤ Real.cos (9571/2048) ∧ Real.cos (9571/2048) ≤ (-195196067/5000000000)) ∧ ((-4996188397/5000000000) ≤ Real.sin (9571/2048) ∧ Real.sin (9571/2048) ≤ (-9992376793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((2857824869/5000000000) ≤ Real.cos (10897/2048) ∧ Real.cos (10897/2048) ≤ (5715649739/10000000000)) ∧ ((-4102784057/5000000000) ≤ Real.sin (10897/2048) ∧ Real.sin (10897/2048) ≤ (-8205568113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((9415034679/10000000000) ≤ Real.cos (3041/512) ∧ Real.cos (3041/512) ≤ (235375867/250000000)) ∧ ((-421254117/1250000000) ≤ Real.sin (3041/512) ∧ Real.sin (3041/512) ≤ (-674006587/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((9692737901/10000000000) ≤ Real.cos (509/2048) ∧ Real.cos (509/2048) ≤ (4846368951/5000000000)) ∧ ((245984389/1000000000) ≤ Real.sin (509/2048) ∧ Real.sin (509/2048) ≤ (2459843891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (71/128) 71 128 (719571/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((24:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2950647/16777216) :=
  rpow_hi 24 (by norm_num) (35/64) 70 128 (2950647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 21 (by norm_num) (9/16) 72 128 (3026713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((21:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (774893/4194304) :=
  rpow_hi 21 (by norm_num) (71/128) 71 128 (774893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 22 (by norm_num) (9/16) 72 128 (1474269/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((22:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1510307/8388608) :=
  rpow_hi 22 (by norm_num) (71/128) 71 128 (1510307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 23 (by norm_num) (9/16) 72 128 (2875727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((23:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1473523/8388608) :=
  rpow_hi 23 (by norm_num) (71/128) 71 128 (1473523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-2436105781/2500000000) ≤ Real.cos (3449/1024) ∧ Real.cos (3449/1024) ≤ (-9744423123/10000000000)) ∧ ((-1123189431/5000000000) ≤ Real.sin (3449/1024) ∧ Real.sin (3449/1024) ≤ (-2246378861/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (137/256) 137 256 (11577685/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 136 256 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-4584336363/5000000000) ≤ Real.cos (5593/2048) ∧ Real.cos (5593/2048) ≤ (-366746909/400000000)) ∧ ((3991921899/10000000000) ≤ Real.sin (5593/2048) ∧ Real.sin (5593/2048) ≤ (39919219/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (137/256) 137 256 (582459/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 136 256 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((8988695749/10000000000) ≤ Real.cos (929/2048) ∧ Real.cos (929/2048) ≤ (35954783/40000000)) ∧ ((2191081281/5000000000) ≤ Real.sin (929/2048) ∧ Real.sin (929/2048) ≤ (4382162563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (137/256) 137 256 (7989573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 136 256 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((-9135148681/10000000000) ≤ Real.cos (1823/512) ∧ Real.cos (1823/512) ≤ (-228378717/250000000)) ∧ ((-2034026707/5000000000) ≤ Real.sin (1823/512) ∧ Real.sin (1823/512) ≤ (-4068053413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (137/256) 137 256 (3545125/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 136 256 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((9831079549/10000000000) ≤ Real.cos (12491/2048) ∧ Real.cos (12491/2048) ≤ (196621591/200000000)) ∧ ((-915133173/5000000000) ≤ Real.sin (12491/2048) ∧ Real.sin (12491/2048) ≤ (-366053269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (137/256) 137 256 (6431129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 136 256 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-3816733439/10000000000) ≤ Real.cos (4019/2048) ∧ Real.cos (4019/2048) ≤ (-1908366719/5000000000)) ∧ ((4621486391/5000000000) ≤ Real.sin (4019/2048) ∧ Real.sin (4019/2048) ≤ (9242972783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (137/256) 137 256 (185059/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 136 256 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((-7774565737/10000000000) ≤ Real.cos (7827/2048) ∧ Real.cos (7827/2048) ≤ (-971820717/1250000000)) ∧ ((-3144683117/5000000000) ≤ Real.sin (7827/2048) ∧ Real.sin (7827/2048) ≤ (-6289366233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (137/256) 137 256 (5513475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 136 256 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((681291191/1000000000) ≤ Real.cos (5593/1024) ∧ Real.cos (5593/1024) ≤ (6812911911/10000000000)) ∧ ((-228753909/312500000) ≤ Real.sin (5593/1024) ∧ Real.sin (5593/1024) ≤ (-7320125087/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (137/256) 137 256 (2588337/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 136 256 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((3993971839/5000000000) ≤ Real.cos (661/1024) ∧ Real.cos (661/1024) ≤ (7987943679/10000000000)) ∧ ((3008020769/5000000000) ≤ Real.sin (661/1024) ∧ Real.sin (661/1024) ≤ (6016041539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp199 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (137/256) 137 256 (4892867/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 136 256 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((-782261541/2000000000) ≤ Real.cos (505/256) ∧ Real.cos (505/256) ≤ (-488913463/1250000000)) ∧ ((920335113/1000000000) ≤ Real.sin (505/256) ∧ Real.sin (505/256) ≤ (9203351131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp202 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (137/256) 137 256 (581195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 136 256 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt204 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp205 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (137/256) 137 256 (2219009/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 136 256 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt207 : ((-2009362643/5000000000) ≤ Real.cos (2201/512) ∧ Real.cos (2201/512) ≤ (-803745057/2000000000)) ∧ ((-9156956213/10000000000) ≤ Real.sin (2201/512) ∧ Real.sin (2201/512) ≤ (-2289239053/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp208 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (137/256) 137 256 (531491/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 136 256 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt210 : ((2899743457/5000000000) ≤ Real.cos (5459/1024) ∧ Real.cos (5459/1024) ≤ (1159897383/2000000000)) ∧ ((-8146530031/10000000000) ≤ Real.sin (5459/1024) ∧ Real.sin (5459/1024) ≤ (-814653003/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp211 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (137/256) 137 256 (4086599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 136 256 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt213 : ((4999827003/5000000000) ≤ Real.cos (12885/2048) ∧ Real.cos (12885/2048) ≤ (9999654007/10000000000)) ∧ ((83185031/10000000000) ≤ Real.sin (12885/2048) ∧ Real.sin (12885/2048) ≤ (10398129/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp214 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (137/256) 137 256 (3938465/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 136 256 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt216 : ((6163176193/10000000000) ≤ Real.cos (1857/2048) ∧ Real.cos (1857/2048) ≤ (3081588097/5000000000)) ∧ ((314999071/400000000) ≤ Real.sin (1857/2048) ∧ Real.sin (1857/2048) ≤ (984372097/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp217 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (137/256) 137 256 (475595/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 136 256 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt219 : ((-1792068943/10000000000) ≤ Real.cos (1793/1024) ∧ Real.cos (1793/1024) ≤ (-896034471/5000000000)) ∧ ((2459528523/2500000000) ≤ Real.sin (1793/1024) ∧ Real.sin (1793/1024) ≤ (9838114093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp220 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (137/256) 137 256 (3683301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 136 256 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt222 : ((-1656613447/2000000000) ≤ Real.cos (163/64) ∧ Real.cos (163/64) ≤ (-4141533617/5000000000)) ∧ ((2801374537/5000000000) ≤ Real.sin (163/64) ∧ Real.sin (163/64) ≤ (224109963/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp223 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (137/256) 137 256 (3572339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 136 256 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt225 : ((-1234388201/1250000000) ≤ Real.cos (3379/1024) ∧ Real.cos (3379/1024) ≤ (-9875105607/10000000000)) ∧ ((-19694103/125000000) ≤ Real.sin (3379/1024) ∧ Real.sin (3379/1024) ≤ (-1575528239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp226 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (137/256) 137 256 (433807/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 136 256 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt228 : ((-257144803/400000000) ≤ Real.cos (8221/2048) ∧ Real.cos (8221/2048) ≤ (-3214310037/5000000000)) ∧ ((-7659820099/10000000000) ≤ Real.sin (8221/2048) ∧ Real.sin (8221/2048) ≤ (-3829910049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp229 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (137/256) 137 256 (422061/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 136 256 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt231 : ((-190284569/10000000000) ≤ Real.cos (2403/512) ∧ Real.cos (2403/512) ≤ (-23785571/1250000000)) ∧ ((-4999094713/5000000000) ≤ Real.sin (2403/512) ∧ Real.sin (2403/512) ≤ (-399927577/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp232 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (137/256) 137 256 (822367/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((21:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3328827/16777216) :=
  rpow_hi 21 (by norm_num) (17/32) 136 256 (3328827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 138 256 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((2:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5788845/8388608) :=
  rpow_hi 2 (by norm_num) (137/256) 137 256 (5788845/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 138 256 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((3:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (9319349/16777216) :=
  rpow_hi 3 (by norm_num) (137/256) 137 256 (9319349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 138 256 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((4:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3994789/8388608) :=
  rpow_hi 4 (by norm_num) (137/256) 137 256 (3994789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 138 256 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((5:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (7090255/16777216) :=
  rpow_hi 5 (by norm_num) (137/256) 137 256 (7090255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 138 256 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((6:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3215567/8388608) :=
  rpow_hi 6 (by norm_num) (137/256) 137 256 (3215567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 138 256 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((7:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5921893/16777216) :=
  rpow_hi 7 (by norm_num) (137/256) 137 256 (5921893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 138 256 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((8:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (689185/2097152) :=
  rpow_hi 8 (by norm_num) (137/256) 137 256 (689185/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 138 256 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((9:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5176679/16777216) :=
  rpow_hi 9 (by norm_num) (137/256) 137 256 (5176679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 138 256 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (((10:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (611609/2097152) :=
  rpow_hi 10 (by norm_num) (137/256) 137 256 (611609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 138 256 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((11:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4649565/16777216) :=
  rpow_hi 11 (by norm_num) (137/256) 137 256 (4649565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 138 256 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((12:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4438023/16777216) :=
  rpow_hi 12 (by norm_num) (137/256) 137 256 (4438023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 138 256 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (((13:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4251933/16777216) :=
  rpow_hi 13 (by norm_num) (137/256) 137 256 (4251933/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 138 256 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((14:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1021651/4194304) :=
  rpow_hi 14 (by norm_num) (137/256) 137 256 (1021651/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 138 256 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (((15:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1969235/8388608) :=
  rpow_hi 15 (by norm_num) (137/256) 137 256 (1969235/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 138 256 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (((16:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3804765/16777216) :=
  rpow_hi 16 (by norm_num) (137/256) 137 256 (3804765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 138 256 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((17:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1841653/8388608) :=
  rpow_hi 17 (by norm_num) (137/256) 137 256 (1841653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 138 256 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (((18:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (446543/2097152) :=
  rpow_hi 18 (by norm_num) (137/256) 137 256 (446543/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 138 256 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (((19:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3470461/16777216) :=
  rpow_hi 19 (by norm_num) (137/256) 137 256 (3470461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (69/128) 138 256 (3337207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((20:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3376493/16777216) :=
  rpow_hi 20 (by norm_num) (137/256) 137 256 (3376493/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (69/128) 138 256 (3250579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((21:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3289473/16777216) :=
  rpow_hi 21 (by norm_num) (137/256) 137 256 (3289473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (56939/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (56939/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19733553656976663563/2048000000000000000) := imul_nn (1232762260624206399/128000000000000000) (19733553656976663563/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1757637/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6861/2048) (1221/524288) (by norm_num) hx2
  have hc2r : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889283723/5000000000) := cos_encl2 _ (6861/2048) (isub (-2447058849/2500000000) (-4889283723/5000000000) (imul_py (-9783414687/10000000000) (-1956677631/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4820709/10000000000) (4820709/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511796299/2500000000) := sin_encl2 _ (6861/2048) (iadd (-2092759467/10000000000) (-511796299/2500000000) (imul_py (-2069975139/10000000000) (-517492381/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2848041/1250000000) (2848041/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4889283723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-511796299/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3350030171/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6657291467/10000000000) := imul_px (-3350030171/5000000000) (-6657291467/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1432496681/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1393732631/10000000000) := imul_px (-1432496681/10000000000) (-1393732631/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1649969829/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3342708533/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1432496681/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1393732631/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62553885104524134061/4096000000000000000) := imul_nn (1953881955394576073/128000000000000000) (62553885104524134061/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (709353/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2767/1024) (1001/262144) (by norm_num) hx3
  have hc3r : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2258392803/2500000000) := cos_encl2 _ (2767/1024) (isub (-2266531971/2500000000) (-2258392803/2500000000) (imul_py (-4524941269/5000000000) (-4524908279/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8122673/5000000000) (8122673/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2144461307/5000000000) := sin_encl2 _ (2767/1024) (iadd (2109888713/5000000000) (2144461307/5000000000) (imul_nn (4254334511/10000000000) (4254365529/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-6911417/2000000000) (6911417/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2258392803/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2144461307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1242900307/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4911409797/10000000000) := imul_px (-1242900307/2500000000) (-4911409797/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (286778281/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (11759603/50000000) := imul_nn (286778281/1250000000) (11759603/50000000) hp3 hs3 (by norm_num)
  have hS3 : (-167166157/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-98043829/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (861729567/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (958187969/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3946710731392804621/204800000000000000) := imul_nn (2465524521250066803/128000000000000000) (3946710731392804621/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (221057/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (427/1024) (2433/524288) (by norm_num) hx4
  have hc4r : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832381533/2000000000) := cos_encl2 _ (427/1024) (isub (9124219389/10000000000) (1832381533/2000000000) (imul_nn (4571507151/5000000000) (571444547/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18794913/10000000000) (18794913/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (511568933/1250000000) := sin_encl2 _ (427/1024) (iadd (4007649173/10000000000) (511568933/1250000000) (imul_nn (4050078513/10000000000) (1012530531/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2121467/500000000) (2121467/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832381533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (511568933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4229026949/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4292738903/10000000000) := imul_nn (4229026949/10000000000) (4292738903/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (116095249/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (191753241/1000000000) := imul_nn (116095249/625000000) (191753241/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2557365379/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2724037639/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2719253551/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2875720379/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9163978529613589561/409600000000000000) := imul_nn (5724770654524775019/256000000000000000) (9163978529613589561/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841661/524288) (1847299/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7205/2048) (2819/524288) (by norm_num) hx5
  have hc5r : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9279766223/10000000000) := cos_encl2 _ (7205/2048) (isub (-4659717839/5000000000) (-9279766223/10000000000) (imul_py (-1859933633/2000000000) (-1162441717/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-19767513/10000000000) (19767513/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1813189471/5000000000) := sin_encl2 _ (7205/2048) (iadd (-3726437293/10000000000) (-1813189471/5000000000) (imul_py (-367643469/1000000000) (-735276309/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-50002603/10000000000) (50002603/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9279766223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1813189471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-483115031/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3800379571/10000000000) := imul_px (-483115031/1250000000) (-3800379571/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1545413633/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-92820337/625000000) := imul_px (-1545413633/10000000000) (-92820337/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-1307554869/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-269085483/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (586919959/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1390594987/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20404198483685379871/819200000000000000) := imul_nn (6373288432040869397/256000000000000000) (20404198483685379871/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6352685/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12395/2048) (6445/1048576) (by norm_num) hx6
  have hc6r : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218573393/1250000000) := cos_encl2 _ (12395/2048) (isub (4860132949/5000000000) (1218573393/1250000000) (imul_nn (9734334581/10000000000) (9734518461/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-14068683/10000000000) (14068683/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229043251/10000000000) := sin_encl2 _ (12395/2048) (iadd (-2348751581/10000000000) (-2229043251/10000000000) (imul_py (-457783807/2000000000) (-2288875797/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-29916273/5000000000) (29916273/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1218573393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2229043251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (28108471/78125000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3659235599/10000000000) := imul_nn (28108471/78125000) (3659235599/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-440814411/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-825063817/10000000000) := imul_px (-440814411/5000000000) (-825063817/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2290329419/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2582893667/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (36526387/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (56553117/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27699544494277799889/1024000000000000000) := imul_nn (6921602400186426103/256000000000000000) (27699544494277799889/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998593/524288) (1005375/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/1024) (3391/524288) (by norm_num) hx7
  have hc7r : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163850237/500000000) := cos_encl2 _ (1957/1024) (isub (-27192091/80000000) (-163850237/500000000) (imul_py (-417255371/1250000000) (-3337973147/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-60968407/10000000000) (60968407/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1889602769/2000000000) := sin_encl2 _ (1957/1024) (iadd (9404636959/10000000000) (1889602769/2000000000) (imul_nn (4713113409/5000000000) (4713211993/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-21589859/10000000000) (21589859/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-163850237/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1889602769/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-146588481/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-139194341/1250000000) := imul_px (-146588481/1250000000) (-139194341/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1597888741/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (651940153/2000000000) := imul_nn (1597888741/5000000000) (651940153/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1117621571/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1469338939/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1743994289/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (765046387/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118401321941758914653/4096000000000000000) := imul_nn (7396573563751850857/256000000000000000) (118401321941758914653/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3957387/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7715/2048) (7307/1048576) (by norm_num) hx8
  have hc8r : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504107733/625000000) := cos_encl2 _ (7715/2048) (isub (-8147521733/10000000000) (-504107733/625000000) (imul_py (-8106721147/10000000000) (-4053262157/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-20400293/5000000000) (20400293/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899185101/5000000000) := sin_encl2 _ (7715/2048) (iadd (-5911495707/10000000000) (-2899185101/5000000000) (imul_py (-1171000807/2000000000) (-2927430937/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7061459/1250000000) (7061459/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-504107733/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899185101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-653263471/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2545132627/10000000000) := imul_px (-653263471/2500000000) (-2545132627/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-189592091/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-228708881/1250000000) := imul_px (-189592091/1000000000) (-228708881/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-1495432313/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-134474211/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (398016917/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1995560887/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125107770208997763229/4096000000000000000) := imul_nn (1953881955395401297/64000000000000000) (125107770208997763229/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2829301/524288) (2837003/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11067/2048) (3851/524288) (by norm_num) hx9
  have hc9r : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286579449/2000000000) := cos_encl2 _ (11067/2048) (isub (3159779489/5000000000) (1286579449/2000000000) (imul_nn (6376142107/10000000000) (1594078529/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-56583129/10000000000) (56583129/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3828186453/5000000000) := sin_encl2 _ (11067/2048) (iadd (-1550050263/2000000000) (-3828186453/5000000000) (imul_py (-1540683203/2000000000) (-3851604103/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-468353/100000000) (468353/100000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286579449/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3828186453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (934007077/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1934440893/10000000000) := imul_nn (934007077/5000000000) (1934440893/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2330583329/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2263166307/10000000000) := imul_px (-2330583329/10000000000) (-2263166307/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (372581841/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (171729441/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-738515661/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-13380271/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65553446305019387391/2048000000000000000) := imul_nn (819029517577649227/25600000000000000) (65553446305019387391/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (605367/1048576) (621385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (599/1024) (8009/1048576) (by norm_num) hx10
  have hc10r : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189755467/5000000000) := cos_encl2 _ (599/1024) (isub (4147459491/5000000000) (4189755467/5000000000) (imul_nn (104213667/125000000) (2084334139/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-21087189/5000000000) (21087189/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5585348541/10000000000) := sin_encl2 _ (599/1024) (iadd (682228337/1250000000) (5585348541/10000000000) (imul_nn (2760753543/5000000000) (5521668151/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-6368039/1000000000) (6368039/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189755467/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5585348541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (72272729/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1189361541/5000000000) := imul_nn (72272729/312500000) (1189361541/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (190213807/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (792766881/5000000000) := imul_nn (190213807/1250000000) (792766881/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2685309169/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3237370287/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (156638959/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (658964171/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136533758937917235957/4096000000000000000) := imul_nn (4264656742670236369/128000000000000000) (136533758937917235957/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994077/1048576) (2010787/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3911/2048) (8355/1048576) (by norm_num) hx11
  have hc11r : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3248977481/10000000000) := cos_encl2 _ (3911/2048) (isub (-3399379299/10000000000) (-3248977481/10000000000) (imul_py (-3324231153/10000000000) (-3324125627/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-37574073/5000000000) (37574073/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9457790887/10000000000) := sin_encl2 _ (3911/2048) (iadd (9404516887/10000000000) (9457790887/10000000000) (imul_nn (294718881/312500000) (4715651791/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5297461/2000000000) (5297461/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3248977481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9457790887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-457992333/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-42960459/500000000) := imul_px (-457992333/5000000000) (-42960459/500000000) hp11 hc11 (by norm_num)
  have hi11 : (2487073947/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1274231361/5000000000) := imul_nn (2487073947/10000000000) (1274231361/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1769324503/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2378161107/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1635134371/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (483298883/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141488099732329778527/4096000000000000000) := imul_nn (8838812953292583091/256000000000000000) (141488099732329778527/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630657/524288) (1639487/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6387/2048) (4415/524288) (by norm_num) hx12
  have hc12r : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999016547/2000000000) := cos_encl2 _ (6387/2048) (isub (-9999300449/10000000000) (-1999016547/2000000000) (imul_py (-9997368827/10000000000) (-9997014357/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-965811/5000000000) (965811/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62714053/2000000000) := sin_encl2 _ (6387/2048) (iadd (72593779/5000000000) (62714053/2000000000) (imul_nn (57343711/2500000000) (229382979/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42093643/5000000000) (42093643/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1999016547/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (62714053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1284584239/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2518707569/10000000000) := imul_px (-1284584239/5000000000) (-2518707569/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (3658649/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (80567121/10000000000) := imul_nn (3658649/1000000000) (80567121/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-31993759/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-70273231/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (51669613/156250000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (789391637/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14604565146455330177/409600000000000000) := imul_nn (9123524864487350643/256000000000000000) (14604565146455330177/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4446017/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4333/1024) (9025/1048576) (by norm_num) hx13
  have hc13r : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-284355207/625000000) := cos_encl2 _ (4333/1024) (isub (-2351232653/5000000000) (-284355207/625000000) (imul_py (-925231997/2000000000) (-4625988633/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-76305321/10000000000) (76305321/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412721147/5000000000) := sin_encl2 _ (4333/1024) (iadd (-2226351141/2500000000) (-4412721147/5000000000) (imul_py (-4432793809/5000000000) (-221631481/250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-19908473/5000000000) (19908473/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-284355207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4412721147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1156479891/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-68544163/625000000) := imul_px (-1156479891/10000000000) (-68544163/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-438022213/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2127383429/10000000000) := imul_px (-438022213/2000000000) (-2127383429/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-978161933/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-123725307/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1116744167/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (454893689/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18783160661376759841/512000000000000000) := imul_nn (117339086517976703/3200000000000000) (18783160661376759841/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2753833/524288) (2762967/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10775/2048) (4567/524288) (by norm_num) hx14
  have hc14r : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058261423/2000000000) := cos_encl2 _ (10775/2048) (isub (5142479331/10000000000) (1058261423/2000000000) (imul_nn (5216794257/10000000000) (5216992189/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-37157463/5000000000) (37157463/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8485526721/10000000000) := sin_encl2 _ (10775/2048) (iadd (-4288369693/5000000000) (-8485526721/10000000000) (imul_py (-8531294891/10000000000) (-533185701/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-9088899/2000000000) (9088899/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1058261423/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8485526721/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (59483899/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (78100613/625000000) := imul_nn (59483899/500000000) (78100613/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-253188329/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1963069493/10000000000) := imul_px (-253188329/1250000000) (-1963069493/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-383322943/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6178369/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-181752493/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-143494737/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602319025002381401/16000000000000000) := imul_nn (9632534565317220947/256000000000000000) (602319025002381401/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6531865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12739/2048) (9497/1048576) (by norm_num) hx15
  have hc15r : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (199717593/200000000) := cos_encl2 _ (12739/2048) (isub (9974071321/10000000000) (199717593/200000000) (imul_nn (155933919/156250000) (1996036031/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1139899/2000000000) (1139899/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107774361/2000000000) := sin_encl2 _ (12739/2048) (iadd (-719679499/10000000000) (-107774361/2000000000) (imul_py (-314644279/5000000000) (-314631373/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90390941/10000000000) (90390941/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (199717593/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-107774361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (444159647/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2270971809/10000000000) := imul_nn (444159647/2000000000) (2270971809/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-163668291/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-119983657/10000000000) := imul_px (-163668291/10000000000) (-119983657/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1454152349/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2283328547/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-268107689/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-131739197/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39467107313915462691/1024000000000000000) := imul_nn (4931049042501780497/128000000000000000) (39467107313915462691/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864765/1048576) (884227/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (427/512) (9731/1048576) (by norm_num) hx16
  have hc16r : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (848504087/1250000000) := cos_encl2 _ (427/512) (isub (1662570569/2500000000) (848504087/1250000000) (imul_nn (1343802563/2000000000) (6719302157/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-68730539/10000000000) (68730539/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7468501147/10000000000) := sin_encl2 _ (427/512) (iadd (7343469229/10000000000) (7468501147/10000000000) (imul_nn (7405825729/10000000000) (7406144647/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-124713/20000000) (124713/20000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (848504087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7468501147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1428661783/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (298037611/2000000000) := imul_nn (1428661783/10000000000) (298037611/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (788788611/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (81978621/500000000) := imul_nn (788788611/5000000000) (81978621/500000000) hp16 hs16 (by norm_num)
  have hS16 : (720703533/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1886758301/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (252573233/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (688047013/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161320334597267843229/4096000000000000000) := imul_nn (2519434966201154183/64000000000000000) (161320334597267843229/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873881/524288) (883815/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3433/2048) (4967/524288) (by norm_num) hx17
  have hc17r : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-479259387/5000000000) := cos_encl2 _ (3433/2048) (isub (-35843409/312500000) (-479259387/5000000000) (imul_py (-526388777/5000000000) (-263182577/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47105767/5000000000) (47105767/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954402367/10000000000) := sin_encl2 _ (3433/2048) (iadd (1986801697/2000000000) (9954402367/10000000000) (imul_nn (994398229/1000000000) (4972214281/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-1994761/2000000000) (1994761/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-479259387/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9954402367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-1948713/80000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-199106587/10000000000) := imul_px (-1948713/80000000) (-199106587/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1031762017/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (528510729/2500000000) := imul_nn (1031762017/5000000000) (528510729/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2639225007/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (714882003/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (5137341/20000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1745068471/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (1285131542854163971/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8228743876145034967/204800000000000000) := imul_nn (1285131542854163971/32000000000000000) (8228743876145034967/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2580647/1048576) (2600793/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1265/512) (10073/1048576) (by norm_num) hx18
  have hc18r : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7772607187/10000000000) := cos_encl2 _ (1265/512) (isub (-315696433/400000000) (-7772607187/10000000000) (imul_py (-7832689711/10000000000) (-7832328301/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-29860557/5000000000) (29860557/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (314603669/500000000) := sin_encl2 _ (1265/512) (iadd (6141299229/10000000000) (314603669/500000000) (imul_nn (3108271439/5000000000) (6216829731/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-75243649/10000000000) (75243649/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7772607187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (314603669/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-406137329/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-156416459/1000000000) := imul_px (-406137329/2500000000) (-156416459/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (617939551/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (129514083/1000000000) := imul_nn (617939551/5000000000) (129514083/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (1014675691/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (80409817/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1902274801/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1196319443/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (10473369448891679943/256000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20956676379351118063/512000000000000000) := imul_nn (10473369448891679943/256000000000000000) (20956676379351118063/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1684239/524288) (1694449/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6599/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4979622999/5000000000) := cos_encl2 _ (6599/2048) (isub (-9975392797/10000000000) (-4979622999/5000000000) (imul_py (-9967555653/10000000000) (-4983541571/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-979643/1250000000) (979643/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141557833/2000000000) := sin_encl2 _ (6599/2048) (iadd (-225483949/2500000000) (-141557833/2000000000) (imul_py (-804881559/10000000000) (-402421701/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-97054237/10000000000) (97054237/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4979622999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-141557833/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1993480211/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-194499071/1000000000) := imul_px (-1993480211/10000000000) (-194499071/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-180242643/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-34556917/2500000000) := imul_px (-180242643/10000000000) (-34556917/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-24470113/250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (13050943/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3624306959/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (580881263/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (10655819697028195293/256000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170573999923941710893/4096000000000000000) := imul_nn (10655819697028195293/256000000000000000) (170573999923941710893/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4115847/1048576) (4136569/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8059/2048) (10361/1048576) (by norm_num) hx20
  have hc20r : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-54242323/78125000) := cos_encl2 _ (8059/2048) (isub (-3542110641/5000000000) (-54242323/78125000) (imul_py (-7013790511/10000000000) (-1402689623/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-70430771/10000000000) (70430771/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14116467/20000000) := sin_encl2 _ (8059/2048) (iadd (-7197188269/10000000000) (-14116467/20000000) (imul_py (-7127884867/10000000000) (-3563768451/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-34651701/5000000000) (34651701/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3542110641/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-54242323/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7197188269/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-14116467/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1376549039/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-658950573/5000000000) := imul_px (-1376549039/10000000000) (-658950573/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-699249939/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-267954221/2000000000) := imul_px (-699249939/5000000000) (-267954221/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2355353559/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1252646431/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2225807081/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3307278999/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (557819113/10000000000) (533634791/5000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (30926546043/10000000000) (11493723079/2500000000) hT hI20 (by norm_num)
  have e3 := icmul (-1376549039/500000000) (-658950573/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (494173047/1250000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (10342069489/5000000000) := iadd (494173047/1250000000) (10342069489/5000000000) (iadd (7871091289/2500000000) (23521080949/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-32742059643/10000000000) (-870246749/500000000) hT hS20 (by norm_num)
  have f2 := imul_py (-1498610797/10000000000) (-198235943/2000000000) hM hI20 (by norm_num)
  have f3 := icmul (-699249939/250000000) (-267954221/100000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (-1238864457/2500000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (12063673377/10000000000) := isub (-1238864457/2500000000) (12063673377/10000000000) (isub (-3968859991/1250000000) (-15906324183/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (293438927/5000000000) (38984299/625000000) hM hr20 (by norm_num)
  have u2 := imul_px (-9720359443/5000000000) (-9307745743/5000000000) hT hi20 (by norm_num)
  have hY := iadd (-2356730129/1250000000) (-8995871351/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4783894393/2500000000) (-18311618657/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (29830841/500000000) (316847629/5000000000) hM hi20 (by norm_num)
  have hYI := isub (-1976927283/1000000000) (-18908235477/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1934925647379/10000000000) (-966507644653/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6513061523/5000000000) (15204353333/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (254752306501/10000000000) (66588001011/2500000000) hw hr20 (by norm_num)
  have g2 := imul_px (-2126328629/10000000000) (-872601163/5000000000) hwi hi20 (by norm_num)
  have hZ := iadd (15789123617/625000000) (132303400859/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2092953797/10000000000) (-1716714249/10000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (258979803013/10000000000) (13529966409/500000000) hw hi20 (by norm_num)
  have hZI := isub (-272692281977/10000000000) (-130348258631/5000000000) g3 g4 (by norm_num)
  have hPR2 : (437558249/312500000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (6242717567/2000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (840610517/2500000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (325969911/156250000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (437558249/312500000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (840610517/2500000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (35/64) (71/128) (56939/4096) (1630007/8388608) (437558249/312500000) (840610517/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (56939/4096) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56939/4096) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19733553656924849073/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (19733553656924849073/2048000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3514905/1048576) (3519975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (2535/1048576) (by norm_num) hx2
  have hc2r : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9769086923/10000000000) := cos_encl2 _ (3435/1024) (isub (-2444832967/2500000000) (-9769086923/10000000000) (imul_py (-4887111839/5000000000) (-9774195113/10000000000) pt57.1 hd2.1 (by norm_num)) (imul_nx (-510819/1000000000) (510819/1000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044656271/5000000000) := sin_encl2 _ (3435/1024) (iadd (-42731567/200000000) (-1044656271/5000000000) (imul_py (-1056474267/5000000000) (-1056471179/5000000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-2953727/1250000000) (2953727/1250000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9769086923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1044656271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3346982933/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3325418543/5000000000) := imul_px (-3346982933/5000000000) (-3325418543/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-292498153/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-177801639/1250000000) := imul_px (-292498153/2000000000) (-177801639/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1653017067/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1674581457/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-292498153/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-177801639/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31276942552210224071/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (31276942552210224071/2048000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2836555/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1387/512) (4021/1048576) (by norm_num) hx3
  have hc3r : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9062609977/10000000000) := cos_encl2 _ (1387/512) (isub (-9094830147/10000000000) (-9062609977/10000000000) (imul_py (-9078753439/10000000000) (-1815737337/2000000000) pt58.1 hd3.1 (by norm_num)) (imul_px (-4019177/2500000000) (4019177/2500000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (845443339/2000000000) := sin_encl2 _ (1387/512) (iadd (4157556833/10000000000) (845443339/2000000000) (imul_nn (4192371351/10000000000) (4192402177/10000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-17407259/5000000000) (17407259/5000000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9062609977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (845443339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-997468143/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-985439543/2000000000) := imul_px (-997468143/2000000000) (-985439543/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (282549737/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2318082867/10000000000) := imul_nn (282549737/1250000000) (2318082867/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1681306581/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1578034801/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (797907131/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (179133951/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39467107313876174781/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (39467107313876174781/2048000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (110491/262144) (112997/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (873/2048) (1253/262144) (by norm_num) hx4
  have hc4r : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (912490889/1000000000) := cos_encl2 _ (873/2048) (isub (2271319499/2500000000) (912490889/1000000000) (imul_nn (9105041437/10000000000) (9105145449/10000000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-19763441/10000000000) (19763441/10000000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4178291331/10000000000) := sin_encl2 _ (873/2048) (iadd (4091202263/10000000000) (4178291331/10000000000) (imul_nn (206736159/500000000) (2067385207/5000000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-43520917/10000000000) (43520917/10000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (912490889/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4178291331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4210977821/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4275403421/10000000000) := imul_nn (4210977821/10000000000) (4275403421/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (379250079/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (978852571/5000000000) := imul_nn (379250079/2000000000) (978852571/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (63241781/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (134868431/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1347078763/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2853374897/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91639785296032095813/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (91639785296032095813/4096000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1847295/524288) (1852929/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7227/2048) (2817/524288) (by norm_num) hx5
  have hc5r : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-461960833/500000000) := cos_encl2 _ (7227/2048) (isub (-2319982127/2500000000) (-461960833/500000000) (imul_py (-4629819707/5000000000) (-4629752877/5000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-10144547/5000000000) (10144547/5000000000) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931578217/2500000000) := sin_encl2 _ (7227/2048) (iadd (-1912935741/5000000000) (-931578217/2500000000) (imul_py (-3776119429/10000000000) (-3776064921/10000000000) pt60.2 hd5.1 (by norm_num)) (imul_nx (-49752053/10000000000) (49752053/10000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-461960833/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-931578217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3848535987/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3783773147/10000000000) := imul_px (-3848535987/10000000000) (-3783773147/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-793325297/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-152605173/1000000000) := imul_px (-793325297/5000000000) (-152605173/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1318864747/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1086404527/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (276876733/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1327323167/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102020992418323042619/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (102020992418323042619/4096000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6352179/1048576) (6364877/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12419/2048) (6349/1048576) (by norm_num) hx6
  have hc6r : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (488692009/500000000) := cos_encl2 _ (12419/2048) (isub (4873663157/5000000000) (488692009/500000000) (imul_nn (4880246893/5000000000) (2440168177/2500000000) pt61.1 hd6.1 (by norm_num)) (imul_nx (-822967/625000000) (822967/625000000) pt61.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057774271/5000000000) := sin_encl2 _ (12419/2048) (iadd (-2233787777/10000000000) (-1057774271/5000000000) (imul_py (-543672023/2500000000) (-2174648227/10000000000) pt61.2 hd6.1 (by norm_num)) (imul_px (-11819937/2000000000) (11819937/2000000000) pt61.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (488692009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057774271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (7215801/20000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1834357297/5000000000) := imul_nn (7215801/20000000) (1834357297/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-838475939/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-783054593/10000000000) := imul_px (-838475939/10000000000) (-783054593/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2289035753/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2582310067/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (269030993/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (272134287/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110798177977007285881/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (110798177977007285881/4096000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (251295/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (985/512) (865/131072) (by norm_num) hx7
  have hc7r : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848860637/2500000000) := cos_encl2 _ (985/512) (isub (-140774659/400000000) (-848860637/2500000000) (imul_py (-3457442157/10000000000) (-1728683433/5000000000) pt62.1 hd7.1 (by norm_num)) (imul_px (-30962159/5000000000) (30962159/5000000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4703052569/5000000000) := sin_encl2 _ (985/512) (iadd (4680133267/5000000000) (4703052569/5000000000) (imul_nn (9383083669/10000000000) (9383288003/10000000000) pt62.2 hd7.1 (by norm_num)) (imul_nx (-4563427/2000000000) (4563427/2000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-848860637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4703052569/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-121423209/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-576900463/5000000000) := imul_px (-121423209/1000000000) (-576900463/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (127228001/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1622620829/5000000000) := imul_nn (127228001/400000000) (1622620829/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1074803663/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1428509141/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1724865509/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (473688779/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118401321941654944039/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (118401321941654944039/4096000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1978573/524288) (1985843/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7743/2048) (3635/524288) (by norm_num) hx8
  have hc8r : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998045701/1250000000) := cos_encl2 _ (7743/2048) (isub (-201681893/250000000) (-998045701/1250000000) (imul_py (-1605183423/2000000000) (-8025724213/10000000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-8271721/2000000000) (8271721/2000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5909498697/10000000000) := sin_encl2 _ (7743/2048) (iadd (-376308303/625000000) (-5909498697/10000000000) (imul_py (-298264373/500000000) (-1193028817/2000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-13911347/2500000000) (13911347/2500000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-998045701/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5909498697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-646829393/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1259730069/5000000000) := imul_px (-646829393/2500000000) (-1259730069/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1931019331/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-372947511/2000000000) := imul_px (-1931019331/10000000000) (-372947511/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1512513909/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1090950997/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1518711687/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1924772677/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31276942552223433919/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (31276942552223433919/1024000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5673997/1048576) (5689331/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11097/2048) (7667/1048576) (by norm_num) hx9
  have hc9r : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6544106031/10000000000) := cos_encl2 _ (11097/2048) (isub (1608164629/2500000000) (6544106031/10000000000) (imul_nn (129765911/200000000) (6488468997/10000000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-27818517/5000000000) (27818517/5000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512308783/2000000000) := sin_encl2 _ (11097/2048) (iadd (-7656632369/10000000000) (-1512308783/2000000000) (imul_py (-1521837969/2000000000) (-7608986439/10000000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-11860631/2500000000) (11860631/2500000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6544106031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512308783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1901445527/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1967882563/10000000000) := imul_nn (1901445527/10000000000) (1967882563/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-287803889/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-223513557/1000000000) := imul_px (-287803889/1250000000) (-223513557/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (194465809/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (438465783/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-31348777/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-310362893/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13110689260993469029/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (13110689260993469029/409600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (621195/1048576) (637301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1229/2048) (8053/1048576) (by norm_num) hx10
  have hc10r : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8296175091/10000000000) := cos_encl2 _ (1229/2048) (isub (820919093/1000000000) (8296175091/10000000000) (imul_nn (8252561319/10000000000) (4126402351/5000000000) pt65.1 hd10.1 (by norm_num)) (imul_px (-43370389/10000000000) (43370389/10000000000) pt65.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2855305869/5000000000) := sin_encl2 _ (1229/2048) (iadd (2791841559/5000000000) (2855305869/5000000000) (imul_nn (5647064157/10000000000) (5647230699/10000000000) pt65.2 hd10.1 (by norm_num)) (imul_px (-63381039/10000000000) (63381039/10000000000) pt65.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8296175091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2855305869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2288825273/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (94202649/400000000) := imul_nn (2288825273/10000000000) (94202649/400000000) hp10 hc10 (by norm_num)
  have hi10 : (1556800803/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (810546347/5000000000) := imul_nn (1556800803/10000000000) (810546347/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2677756891/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3231997791/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (386540689/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1310729801/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68266879468906547263/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (68266879468906547263/2048000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2010395/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3943/2048) (8421/1048576) (by norm_num) hx11
  have hc11r : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697878071/5000000000) := cos_encl2 _ (3943/2048) (isub (-3546498907/10000000000) (-1697878071/5000000000) (imul_py (-1735591747/5000000000) (-694214311/2000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-75315413/10000000000) (75315413/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9406090023/10000000000) := sin_encl2 _ (3943/2048) (iadd (9350034201/10000000000) (9406090023/10000000000) (imul_nn (9377910899/10000000000) (375128533/400000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-13938349/5000000000) (13938349/5000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1697878071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9406090023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-59726687/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-898025569/10000000000) := imul_px (-59726687/625000000) (-898025569/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1236332857/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (253453159/1000000000) := imul_nn (1236332857/5000000000) (253453159/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1722129899/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1166986111/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (811436773/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3845261391/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141488099732225580157/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (141488099732225580157/4096000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1639477/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6421/2048) (4299/524288) (by norm_num) hx12
  have hc12r : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998943179/10000000000) := cos_encl2 _ (6421/2048) (isub (-5000159429/5000000000) (-9998943179/10000000000) (imul_py (-9999799103/10000000000) (-4999731467/5000000000) pt67.1 hd12.1 (by norm_num)) (imul_px (-103951/2000000000) (103951/2000000000) pt67.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817279/125000000) := sin_encl2 _ (6421/2048) (iadd (-9305177/5000000000) (1817279/125000000) (imul_nn (63384917/10000000000) (63387049/10000000000) pt67.2 hd12.1 (by norm_num)) (imul_nx (-81995271/10000000000) (81995271/10000000000) pt67.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9998943179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1817279/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1284715071/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2519680381/10000000000) := imul_px (-1284715071/5000000000) (-2519680381/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-298853/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (37353781/10000000000) := imul_px (-298853/625000000) (37353781/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-847300243/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-185708159/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (810241361/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (970653793/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146045651464449046461/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (146045651464449046461/4096000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1111341/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (2175/512) (2259/262144) (by norm_num) hx13
  have hc13r : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4401130763/10000000000) := cos_encl2 _ (2175/512) (isub (-4555396237/10000000000) (-4401130763/10000000000) (imul_py (-4478346641/10000000000) (-4478180359/10000000000) pt68.1 hd13.1 (by norm_num)) (imul_nx (-19262399/2500000000) (19262399/2500000000) pt68.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-556390011/625000000) := sin_encl2 _ (2175/512) (iadd (-8979755581/10000000000) (-556390011/625000000) (imul_py (-8941163871/10000000000) (-4470415943/5000000000) pt68.2 hd13.1 (by norm_num)) (imul_nx (-3859171/1000000000) (3859171/1000000000) pt68.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4401130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-556390011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-560155557/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-530448919/5000000000) := imul_px (-560155557/5000000000) (-530448919/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-552099063/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-42917913/200000000) := imul_px (-552099063/2500000000) (-42917913/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-1967611357/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1246605997/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (129071149/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (868359761/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1878316066136372081/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (1878316066136372081/51200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2762961/524288) (2772271/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10811/2048) (4655/524288) (by norm_num) hx14
  have hc14r : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (170033239/312500000) := cos_encl2 _ (10811/2048) (isub (1322752537/2500000000) (170033239/312500000) (imul_nn (2682965571/5000000000) (2683071327/5000000000) pt69.1 hd14.1 (by norm_num)) (imul_nx (-37460497/5000000000) (37460497/5000000000) pt69.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4195149823/5000000000) := sin_encl2 _ (10811/2048) (iadd (-2121480269/2500000000) (-4195149823/5000000000) (imul_py (-4219138331/5000000000) (-421897203/500000000) pt69.2 hd14.1 (by norm_num)) (imul_px (-23822207/5000000000) (23822207/5000000000) pt69.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (170033239/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4195149823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (244807917/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1284976727/10000000000) := imul_nn (244807917/2000000000) (1284976727/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2004058727/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-38820787/200000000) := imul_px (-2004058727/10000000000) (-38820787/200000000) hp14 hs14 (by norm_num)
  have hS14 : (-185892943/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3837073/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-194297907/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-51079957/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154193670400505269469/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (154193670400505269469/4096000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3265641/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12775/2048) (4759/524288) (by norm_num) hx15
  have hc15r : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249227291/1250000000) := cos_encl2 _ (12775/2048) (isub (9985169023/10000000000) (1249227291/1250000000) (imul_nn (312165247/312500000) (9989699447/10000000000) pt70.1 hd15.1 (by norm_num)) (imul_nx (-4118881/10000000000) (4118881/10000000000) pt70.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363071601/10000000000) := sin_encl2 _ (12775/2048) (iadd (-272222371/5000000000) (-363071601/10000000000) (imul_py (-453767519/10000000000) (-56718603/1250000000) pt70.2 hd15.1 (by norm_num)) (imul_px (-90677223/10000000000) (90677223/10000000000) pt70.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1249227291/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363071601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2223269217/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (227277721/1000000000) := imul_nn (2223269217/10000000000) (227277721/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1238167/100000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-16168097/2000000000) := imul_px (-1238167/100000000) (-16168097/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (295939489/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (115557397/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-219061247/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-285160313/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78934214627778712319/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (78934214627778712319/2048000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (883773/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1745/2048) (9667/1048576) (by norm_num) hx16
  have hc16r : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6653796923/10000000000) := cos_encl2 _ (1745/2048) (isub (6514744209/10000000000) (6653796923/10000000000) (imul_nn (3292065329/5000000000) (3292205237/5000000000) pt71.1 hd16.1 (by norm_num)) (imul_px (-69386449/10000000000) (69386449/10000000000) pt71.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1896756463/2500000000) := sin_encl2 _ (1745/2048) (iadd (3732650207/5000000000) (1896756463/2500000000) (imul_nn (7526003211/10000000000) (1505264611/2000000000) pt71.2 hd16.1 (by norm_num)) (imul_px (-60702797/10000000000) (60702797/10000000000) pt71.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6653796923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1896756463/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (699772257/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1460719053/10000000000) := imul_nn (699772257/5000000000) (1460719053/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (40093747/250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (333118469/2000000000) := imul_nn (40093747/250000000) (333118469/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2879241959/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3771866993/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (101688729/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (43138501/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40330083649290840041/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (40330083649290840041/1024000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1767617/1048576) (1787711/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (217/128) (10047/1048576) (by norm_num) hx17
  have hc17r : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146815817/10000000000) := cos_encl2 _ (217/128) (isub (-41781891/312500000) (-1146815817/10000000000) (imul_py (-124194667/1000000000) (-1241889659/10000000000) pt72.1 hd17.1 (by norm_num)) (imul_px (-47536921/5000000000) (47536921/5000000000) pt72.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986895703/2000000000) := sin_encl2 _ (217/128) (iadd (9910223447/10000000000) (1986895703/2000000000) (imul_nn (9922123241/10000000000) (9922578721/10000000000) pt72.2 hd17.1 (by norm_num)) (imul_nx (-5949897/5000000000) (5949897/5000000000) pt72.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1146815817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1986895703/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-70986651/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-238220251/10000000000) := imul_px (-70986651/2500000000) (-238220251/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (205858333/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (421962327/2000000000) := imul_nn (205858333/1000000000) (421962327/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (519059071/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1766823371/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (102681079/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3490243667/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20571859690349519917/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4116322939009097999/102400000000000000) := imul_nn (20571859690349519917/512000000000000000) (4116322939009097999/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (650151/262144) (655193/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (5099/2048) (2521/262144) (by norm_num) hx18
  have hc18r : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1972735133/2500000000) := cos_encl2 _ (5099/2048) (isub (-8007990441/10000000000) (-1972735133/2500000000) (imul_py (-7949649291/10000000000) (-3974640841/5000000000) pt73.1 hd18.1 (by norm_num)) (imul_px (-1166823/200000000) (1166823/200000000) pt73.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1228600899/2000000000) := sin_encl2 _ (5099/2048) (iadd (1497455691/2500000000) (1228600899/2000000000) (imul_nn (1516568341/2500000000) (1213310779/2000000000) pt73.2 hd18.1 (by norm_num)) (imul_nx (-382253/50000000) (382253/50000000) pt73.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1972735133/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1228600899/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-329667973/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-158797807/1000000000) := imul_px (-329667973/2000000000) (-158797807/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (602697939/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (632228477/5000000000) := imul_nn (602697939/5000000000) (632228477/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (94695549/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (30401073/156250000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3772422853/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4754700621/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (167653411034704347561/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10483306930452903911/256000000000000000) := imul_nn (167653411034704347561/4096000000000000000) (10483306930452903911/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (847221/262144) (852363/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6639/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9939655023/10000000000) := cos_encl2 _ (6639/2048) (isub (-4979868429/5000000000) (-9939655023/10000000000) (imul_py (-9949935209/10000000000) (-310920521/312500000) pt74.1 hd19.1 (by norm_num)) (imul_nx (-9801649/10000000000) (9801649/10000000000) pt74.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90176157/1000000000) := sin_encl2 _ (6639/2048) (iadd (-1096979341/10000000000) (-90176157/1000000000) (imul_py (-999394489/10000000000) (-499673211/5000000000) pt74.2 hd19.1 (by norm_num)) (imul_nx (-24396213/2500000000) (24396213/2500000000) pt74.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9939655023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-90176157/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1990351531/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1941164691/10000000000) := imul_px (-1990351531/10000000000) (-1941164691/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-219220101/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-2751711/156250000) := imul_px (-219220101/10000000000) (-2751711/156250000) hp19 hs19 (by norm_num)
  have hS19 : (-1043396041/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (4503981/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (55518793/156250000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4578591117/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (170573999923837057011/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85327442347663846421/2048000000000000000) := imul_nn (170573999923837057011/4096000000000000000) (85327442347663846421/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4136101/1048576) (4157275/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8099/2048) (10587/1048576) (by norm_num) hx20
  have hc20r : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3399779229/5000000000) := cos_encl2 _ (8099/2048) (isub (-1736645367/2500000000) (-3399779229/5000000000) (imul_py (-6873245129/10000000000) (-6872894797/10000000000) pt75.1 hd20.1 (by norm_num)) (imul_nx (-73336339/10000000000) (73336339/10000000000) pt75.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7193738473/10000000000) := sin_encl2 _ (8099/2048) (iadd (-293316033/400000000) (-7193738473/10000000000) (imul_py (-7263504761/10000000000) (-7263134537/10000000000) pt75.2 hd20.1 (by norm_num)) (imul_nx (-2168627/312500000) (2168627/312500000) pt75.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3399779229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7193738473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-53992159/400000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1290670243/10000000000) := imul_px (-53992159/400000000) (-1290670243/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1424870453/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-682746111/5000000000) := imul_px (-1424870453/10000000000) (-682746111/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-149575001/625000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-643083131/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2128332299/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (642619779/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp77 rp78 h1 h2
  have hx21r : (173352063081480345659/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (541982078710636291/12800000000000000) := imul_nn (173352063081480345659/4096000000000000000) (541982078710636291/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4847739/1048576) (4868997/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9489/2048) (10629/1048576) (by norm_num) hx21
  have hc21r : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-688967983/10000000000) := cos_encl2 _ (9489/2048) (isub (-111388369/1250000000) (-688967983/10000000000) (imul_py (-790057763/10000000000) (-197504293/2500000000) pt76.1 hd21.1 (by norm_num)) (imul_nx (-101049189/10000000000) (101049189/10000000000) pt76.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9960220931/10000000000) := sin_encl2 _ (9489/2048) (iadd (-4988375043/5000000000) (-9960220931/10000000000) (imul_py (-9968741583/10000000000) (-4984114717/5000000000) pt76.2 hd21.1 (by norm_num)) (imul_nx (-8008503/10000000000) (8008503/10000000000) pt76.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-111388369/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-688967983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4988375043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9960220931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-168593757/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-127285863/10000000000) := imul_px (-168593757/10000000000) (-127285863/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-943779963/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1840136773/10000000000) := imul_px (-943779963/5000000000) (-1840136773/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2561793773/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-11307617/80000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (240772373/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (686481061/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (629427899/10000000000) (290203201/2500000000) hM hS21 (by norm_num)
  have e2 := imul_nn (3347006383/10000000000) (3818953137/2000000000) hT hI21 (by norm_num)
  have e3 := icmul (-3540468897/10000000000) (-2673003123/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (87193077/2000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (8791287683/5000000000) := iadd (87193077/2000000000) (8791287683/5000000000) (iadd (1988217141/5000000000) (20255578489/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8907174321/2500000000) (-1964857191/1000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-311061731/5000000000) (-107218947/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-19819379223/5000000000) (-38642872233/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (390174237/1250000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (10306154999/5000000000) := isub (390174237/1250000000) (10306154999/5000000000) (isub (-35521478337/10000000000) (-297288257/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (11336397/2000000000) (76394047/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-13125822601/5000000000) (-3197495963/1250000000) hT hi21 (by norm_num)
  have hY := iadd (-26194963217/10000000000) (-25503573657/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2344753897/10000000000) (-1769416443/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (409717953/5000000000) (53456287/625000000) hM hi21 (by norm_num)
  have hYI := isub (-3200054489/10000000000) (-2588852349/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-968379374743/5000000000) (-1934847522377/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1629037857/1250000000) (15211563111/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (4925574733/2000000000) (16326271699/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-574254739/2000000000) (-599530493/2500000000) hwi hi21 (by norm_num)
  have hZ := iadd (2175659997/1000000000) (15127210713/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-128228729/5000000000) (-165882791/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (356038407607/10000000000) (182787410093/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-91457819411/2500000000) (-178102145199/5000000000) g3 g4 (by norm_num)
  have hPR2 : (13274087927/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (30800114203/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (59282173/200000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (4159765631/2000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13274087927/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (59282173/200000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (35/64) (71/128) (28483/2048) (793545/4194304) (13274087927/10000000000) (59282173/200000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (56939/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (56939/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19733553656976663563/2048000000000000000) := imul_nn (1232762260624206399/128000000000000000) (19733553656976663563/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1757637/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6861/2048) (1221/524288) (by norm_num) hx2
  have hc2r : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889283723/5000000000) := cos_encl2 _ (6861/2048) (isub (-2447058849/2500000000) (-4889283723/5000000000) (imul_py (-9783414687/10000000000) (-1956677631/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4820709/10000000000) (4820709/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511796299/2500000000) := sin_encl2 _ (6861/2048) (iadd (-2092759467/10000000000) (-511796299/2500000000) (imul_py (-2069975139/10000000000) (-517492381/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2848041/1250000000) (2848041/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4889283723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-511796299/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-416492273/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6621337903/10000000000) := imul_px (-416492273/625000000) (-6621337903/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1424760419/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1386205597/10000000000) := imul_px (-1424760419/10000000000) (-1386205597/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (208507727/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3378662097/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1424760419/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1386205597/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62553885104524134061/4096000000000000000) := imul_nn (1953881955394576073/128000000000000000) (62553885104524134061/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (709353/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2767/1024) (1001/262144) (by norm_num) hx3
  have hc3r : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2258392803/2500000000) := cos_encl2 _ (2767/1024) (isub (-2266531971/2500000000) (-2258392803/2500000000) (imul_py (-4524941269/5000000000) (-4524908279/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8122673/5000000000) (8122673/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2144461307/5000000000) := sin_encl2 _ (2767/1024) (iadd (2109888713/5000000000) (2144461307/5000000000) (imul_nn (4254334511/10000000000) (4254365529/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-6911417/2000000000) (6911417/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2258392803/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2144461307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-616139131/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4869436027/10000000000) := imul_px (-616139131/1250000000) (-4869436027/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (568654847/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2331820673/10000000000) := imul_nn (568654847/2500000000) (2331820673/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-199123677/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-149077393/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (849858969/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (236403769/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3946710731392804621/204800000000000000) := imul_nn (2465524521250066803/128000000000000000) (3946710731392804621/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (221057/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (427/1024) (2433/524288) (by norm_num) hx4
  have hc4r : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832381533/2000000000) := cos_encl2 _ (427/1024) (isub (9124219389/10000000000) (1832381533/2000000000) (imul_nn (4571507151/5000000000) (571444547/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18794913/10000000000) (18794913/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (511568933/1250000000) := sin_encl2 _ (427/1024) (iadd (4007649173/10000000000) (511568933/1250000000) (imul_nn (4050078513/10000000000) (1012530531/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2121467/500000000) (2121467/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832381533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (511568933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4183471701/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (849299599/2000000000) := imul_nn (4183471701/10000000000) (849299599/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1837514661/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1896876963/10000000000) := imul_nn (1837514661/10000000000) (1896876963/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (518096457/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (551144813/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (268737363/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2842492039/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9163978529613589561/409600000000000000) := imul_nn (5724770654524775019/256000000000000000) (9163978529613589561/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841661/524288) (1847299/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7205/2048) (2819/524288) (by norm_num) hx5
  have hc5r : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9279766223/10000000000) := cos_encl2 _ (7205/2048) (isub (-4659717839/5000000000) (-9279766223/10000000000) (imul_py (-1859933633/2000000000) (-1162441717/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-19767513/10000000000) (19767513/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1813189471/5000000000) := sin_encl2 _ (7205/2048) (iadd (-3726437293/10000000000) (-1813189471/5000000000) (imul_py (-367643469/1000000000) (-735276309/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-50002603/10000000000) (50002603/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9279766223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1813189471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3816628339/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-938223339/2500000000) := imul_px (-3816628339/10000000000) (-938223339/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-763051899/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-293313713/2000000000) := imul_px (-763051899/5000000000) (-293313713/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-613073027/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-997169291/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (145158729/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (687961737/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20404198483685379871/819200000000000000) := imul_nn (6373288432040869397/256000000000000000) (20404198483685379871/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6352685/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12395/2048) (6445/1048576) (by norm_num) hx6
  have hc6r : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218573393/1250000000) := cos_encl2 _ (12395/2048) (isub (4860132949/5000000000) (1218573393/1250000000) (imul_nn (9734334581/10000000000) (9734518461/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-14068683/10000000000) (14068683/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229043251/10000000000) := sin_encl2 _ (12395/2048) (iadd (-2348751581/10000000000) (-2229043251/10000000000) (imul_py (-457783807/2000000000) (-2288875797/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-29916273/5000000000) (29916273/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1218573393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2229043251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3547871653/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1804185047/5000000000) := imul_nn (3547871653/10000000000) (1804185047/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-217343417/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-813594961/10000000000) := imul_px (-217343417/2500000000) (-813594961/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2321725599/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2611200803/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (72974041/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (562328513/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27699544494277799889/1024000000000000000) := imul_nn (6921602400186426103/256000000000000000) (27699544494277799889/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998593/524288) (1005375/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/1024) (3391/524288) (by norm_num) hx7
  have hc7r : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163850237/500000000) := cos_encl2 _ (1957/1024) (isub (-27192091/80000000) (-163850237/500000000) (imul_py (-417255371/1250000000) (-3337973147/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-60968407/10000000000) (60968407/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1889602769/2000000000) := sin_encl2 _ (1957/1024) (iadd (9404636959/10000000000) (1889602769/2000000000) (imul_nn (4713113409/5000000000) (4713211993/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-21589859/10000000000) (21589859/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-163850237/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1889602769/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1155014659/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1096754069/10000000000) := imul_px (-1155014659/10000000000) (-1096754069/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (314756147/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1605260071/5000000000) := imul_nn (314756147/1000000000) (1605260071/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (58335547/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (757223367/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1719728817/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (754569731/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118401321941758914653/4096000000000000000) := imul_nn (7396573563751850857/256000000000000000) (118401321941758914653/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3957387/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7715/2048) (7307/1048576) (by norm_num) hx8
  have hc8r : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504107733/625000000) := cos_encl2 _ (7715/2048) (isub (-8147521733/10000000000) (-504107733/625000000) (imul_py (-8106721147/10000000000) (-4053262157/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-20400293/5000000000) (20400293/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899185101/5000000000) := sin_encl2 _ (7715/2048) (iadd (-5911495707/10000000000) (-2899185101/5000000000) (imul_py (-1171000807/2000000000) (-2927430937/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7061459/1250000000) (7061459/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-504107733/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899185101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2570946351/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2504119453/10000000000) := imul_px (-2570946351/10000000000) (-2504119453/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1865369473/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-450046769/2500000000) := imul_px (-1865369473/10000000000) (-450046769/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1404235411/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-989672719/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1574088161/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1972661579/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125107770208997763229/4096000000000000000) := imul_nn (1953881955395401297/64000000000000000) (125107770208997763229/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2829301/524288) (2837003/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11067/2048) (3851/524288) (by norm_num) hx9
  have hc9r : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286579449/2000000000) := cos_encl2 _ (11067/2048) (isub (3159779489/5000000000) (1286579449/2000000000) (imul_nn (6376142107/10000000000) (1594078529/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-56583129/10000000000) (56583129/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3828186453/5000000000) := sin_encl2 _ (11067/2048) (iadd (-1550050263/2000000000) (-3828186453/5000000000) (imul_py (-1540683203/2000000000) (-3851604103/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-468353/100000000) (468353/100000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286579449/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3828186453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (114763853/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (475379503/2500000000) := imul_nn (114763853/625000000) (475379503/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-229091837/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2224648543/10000000000) := imul_px (-229091837/1000000000) (-2224648543/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (431986237/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (911845293/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-716830209/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-62996741/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65553446305019387391/2048000000000000000) := imul_nn (819029517577649227/25600000000000000) (65553446305019387391/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (605367/1048576) (621385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (599/1024) (8009/1048576) (by norm_num) hx10
  have hc10r : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189755467/5000000000) := cos_encl2 _ (599/1024) (isub (4147459491/5000000000) (4189755467/5000000000) (imul_nn (104213667/125000000) (2084334139/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-21087189/5000000000) (21087189/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5585348541/10000000000) := sin_encl2 _ (599/1024) (iadd (682228337/1250000000) (5585348541/10000000000) (imul_nn (2760753543/5000000000) (5521668151/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-6368039/1000000000) (6368039/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189755467/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5585348541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (227149553/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1168157561/5000000000) := imul_nn (227149553/1000000000) (1168157561/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1494581077/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (155726681/1000000000) := imul_nn (1494581077/10000000000) (155726681/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2703481767/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (649632083/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (194437717/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (652639923/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136533758937917235957/4096000000000000000) := imul_nn (4264656742670236369/128000000000000000) (136533758937917235957/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994077/1048576) (2010787/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3911/2048) (8355/1048576) (by norm_num) hx11
  have hc11r : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3248977481/10000000000) := cos_encl2 _ (3911/2048) (isub (-3399379299/10000000000) (-3248977481/10000000000) (imul_py (-3324231153/10000000000) (-3324125627/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-37574073/5000000000) (37574073/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9457790887/10000000000) := sin_encl2 _ (3911/2048) (iadd (9404516887/10000000000) (9457790887/10000000000) (imul_nn (294718881/312500000) (4715651791/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5297461/2000000000) (5297461/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3248977481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9457790887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-449492373/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-843263117/10000000000) := imul_px (-449492373/5000000000) (-843263117/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2440916341/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (625291339/2500000000) := imul_nn (2440916341/10000000000) (625291339/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1804497021/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1202448649/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3218667209/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1903222601/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141488099732329778527/4096000000000000000) := imul_nn (8838812953292583091/256000000000000000) (141488099732329778527/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630657/524288) (1639487/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6387/2048) (4415/524288) (by norm_num) hx12
  have hc12r : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999016547/2000000000) := cos_encl2 _ (6387/2048) (isub (-9999300449/10000000000) (-1999016547/2000000000) (imul_py (-9997368827/10000000000) (-9997014357/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-965811/5000000000) (965811/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62714053/2000000000) := sin_encl2 _ (6387/2048) (iadd (72593779/5000000000) (62714053/2000000000) (imul_nn (57343711/2500000000) (229382979/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42093643/5000000000) (42093643/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1999016547/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (62714053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-157485837/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2470282949/10000000000) := imul_px (-157485837/625000000) (-2470282949/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (35883079/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (79018129/10000000000) := imul_nn (35883079/10000000000) (79018129/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-715276371/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-65385651/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (203409393/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3885463331/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14604565146455330177/409600000000000000) := imul_nn (9123524864487350643/256000000000000000) (14604565146455330177/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4446017/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4333/1024) (9025/1048576) (by norm_num) hx13
  have hc13r : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-284355207/625000000) := cos_encl2 _ (4333/1024) (isub (-2351232653/5000000000) (-284355207/625000000) (imul_py (-925231997/2000000000) (-4625988633/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-76305321/10000000000) (76305321/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412721147/5000000000) := sin_encl2 _ (4333/1024) (iadd (-2226351141/2500000000) (-4412721147/5000000000) (imul_py (-4432793809/5000000000) (-221631481/250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-19908473/5000000000) (19908473/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-284355207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4412721147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1133536293/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-537474421/5000000000) := imul_px (-1133536293/10000000000) (-537474421/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-429332217/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1042588937/5000000000) := imul_px (-429332217/2000000000) (-1042588937/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-231101583/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1140334493/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1107889203/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1800285457/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18783160661376759841/512000000000000000) := imul_nn (117339086517976703/3200000000000000) (18783160661376759841/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2753833/524288) (2762967/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10775/2048) (4567/524288) (by norm_num) hx14
  have hc14r : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058261423/2000000000) := cos_encl2 _ (10775/2048) (isub (5142479331/10000000000) (1058261423/2000000000) (imul_nn (5216794257/10000000000) (5216992189/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-37157463/5000000000) (37157463/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8485526721/10000000000) := sin_encl2 _ (10775/2048) (iadd (-4288369693/5000000000) (-8485526721/10000000000) (imul_py (-8531294891/10000000000) (-533185701/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-9088899/2000000000) (9088899/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1058261423/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8485526721/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (233080143/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (244821973/2000000000) := imul_nn (233080143/2000000000) (244821973/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-992086743/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1923009947/10000000000) := imul_px (-992086743/5000000000) (-1923009947/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-683411949/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (20943843/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-876284283/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-12272449/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp105 rp106 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602319025002381401/16000000000000000) := imul_nn (9632534565317220947/256000000000000000) (602319025002381401/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6531865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12739/2048) (9497/1048576) (by norm_num) hx15
  have hc15r : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (199717593/200000000) := cos_encl2 _ (12739/2048) (isub (9974071321/10000000000) (199717593/200000000) (imul_nn (155933919/156250000) (1996036031/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1139899/2000000000) (1139899/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107774361/2000000000) := sin_encl2 _ (12739/2048) (iadd (-719679499/10000000000) (-107774361/2000000000) (imul_py (-314644279/5000000000) (-314631373/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90390941/10000000000) (90390941/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (199717593/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-107774361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2174307069/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (111171521/500000000) := imul_nn (2174307069/10000000000) (111171521/500000000) hp15 hc15 (by norm_num)
  have hi15 : (-160241997/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-58735933/5000000000) := imul_px (-160241997/10000000000) (-58735933/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (18636189/125000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (72100181/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-25913157/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-60049089/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39467107313915462691/1024000000000000000) := imul_nn (4931049042501780497/128000000000000000) (39467107313915462691/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864765/1048576) (884227/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (427/512) (9731/1048576) (by norm_num) hx16
  have hc16r : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (848504087/1250000000) := cos_encl2 _ (427/512) (isub (1662570569/2500000000) (848504087/1250000000) (imul_nn (1343802563/2000000000) (6719302157/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-68730539/10000000000) (68730539/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7468501147/10000000000) := sin_encl2 _ (427/512) (iadd (7343469229/10000000000) (7468501147/10000000000) (imul_nn (7405825729/10000000000) (7406144647/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-124713/20000000) (124713/20000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (848504087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7468501147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (34951219/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1458256349/10000000000) := imul_nn (34951219/250000000) (1458256349/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (61750931/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1604439711/10000000000) := imul_nn (61750931/400000000) (1604439711/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (72223597/250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3765462141/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (101449399/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (272848671/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161320334597267843229/4096000000000000000) := imul_nn (2519434966201154183/64000000000000000) (161320334597267843229/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873881/524288) (883815/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3433/2048) (4967/524288) (by norm_num) hx17
  have hc17r : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-479259387/5000000000) := cos_encl2 _ (3433/2048) (isub (-35843409/312500000) (-479259387/5000000000) (imul_py (-526388777/5000000000) (-263182577/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47105767/5000000000) (47105767/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954402367/10000000000) := sin_encl2 _ (3433/2048) (iadd (1986801697/2000000000) (9954402367/10000000000) (imul_nn (994398229/1000000000) (4972214281/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-1994761/2000000000) (1994761/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-479259387/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9954402367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-119128293/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-48686979/2500000000) := imul_px (-119128293/5000000000) (-48686979/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1009175569/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (516940821/2500000000) := imul_nn (1009175569/5000000000) (516940821/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1325343647/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (142828569/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2525598133/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3432006639/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp111 rp112 h1 h2
  have hx18r : (1285131542854163971/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8228743876145034967/204800000000000000) := imul_nn (1285131542854163971/32000000000000000) (8228743876145034967/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2580647/1048576) (2600793/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1265/512) (10073/1048576) (by norm_num) hx18
  have hc18r : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7772607187/10000000000) := cos_encl2 _ (1265/512) (isub (-315696433/400000000) (-7772607187/10000000000) (imul_py (-7832689711/10000000000) (-7832328301/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-29860557/5000000000) (29860557/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (314603669/500000000) := sin_encl2 _ (1265/512) (iadd (6141299229/10000000000) (314603669/500000000) (imul_nn (3108271439/5000000000) (6216829731/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-75243649/10000000000) (75243649/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-315696433/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7772607187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6141299229/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (314603669/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-794138153/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-382309991/2500000000) := imul_px (-794138153/5000000000) (-382309991/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (604142213/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (316555717/2500000000) := imul_nn (604142213/5000000000) (316555717/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (265602747/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2041474261/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3733882559/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4698229507/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp113 rp114 h1 h2
  have hx19r : (10473369448891679943/256000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20956676379351118063/512000000000000000) := imul_nn (10473369448891679943/256000000000000000) (20956676379351118063/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1684239/524288) (1694449/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6599/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4979622999/5000000000) := cos_encl2 _ (6599/2048) (isub (-9975392797/10000000000) (-4979622999/5000000000) (imul_py (-9967555653/10000000000) (-4983541571/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-979643/1250000000) (979643/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141557833/2000000000) := sin_encl2 _ (6599/2048) (iadd (-225483949/2500000000) (-141557833/2000000000) (imul_py (-804881559/10000000000) (-402421701/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-97054237/10000000000) (97054237/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9975392797/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4979622999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-225483949/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-141557833/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1948147073/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-190075969/1000000000) := imul_px (-1948147073/10000000000) (-190075969/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-176143799/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-135084233/10000000000) := imul_px (-176143799/10000000000) (-135084233/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-177147217/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (140714571/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (88943469/250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2281572637/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-31330979/5000000000) (394429351/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (2471655619/500000000) (12686568787/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-37014794387/10000000000) (-3611443411/1000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (2471131207/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (3464104897/1250000000) := iadd (2471131207/2000000000) (3464104897/1250000000) (iadd (24685225211/5000000000) (31913636643/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2462545261/2000000000) (978045283/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-203202563/1000000000) (-1556510707/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-3346732181/10000000000) (-2566600427/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-8189615171/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (7334848377/10000000000) := isub (-8189615171/10000000000) (7334848377/10000000000) (isub (-5378107799/5000000000) (997029049/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (207895591/2500000000) (216883561/2500000000) hM hr19 (by norm_num)
  have u2 := imul_px (-153037289/625000000) (-3665883/19531250) hT hi19 (by norm_num)
  have hY := iadd (-80850713/500000000) (-252349463/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1692589511/625000000) (-26410164911/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (59099351/10000000000) (19609759/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-6789967803/2500000000) (-13234632131/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1934917102457/10000000000) (-30203230381/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (7598571777/5000000000) (17376403809/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (183709065011/5000000000) (75390061793/2000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-153037289/5000000000) (-25661181/1250000000) hwi hi19 (by norm_num)
  have hZ := iadd (91778013861/2500000000) (376745019517/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1692589511/5000000000) (-2888611787/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (407998021/156250000) (17041182459/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-1873377197/500000000) (-29000485131/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2894099111/2000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (30173736743/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2440342813/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (20787588873/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2894099111/2000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2440342813/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (71/128) (9/16) (56939/4096) (3276511/16777216) (2894099111/2000000000) (2440342813/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (56939/4096) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56939/4096) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (19733553656924849073/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (19733553656924849073/2048000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3514905/1048576) (3519975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (2535/1048576) (by norm_num) hx2
  have hc2r : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9769086923/10000000000) := cos_encl2 _ (3435/1024) (isub (-2444832967/2500000000) (-9769086923/10000000000) (imul_py (-4887111839/5000000000) (-9774195113/10000000000) pt57.1 hd2.1 (by norm_num)) (imul_nx (-510819/1000000000) (510819/1000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044656271/5000000000) := sin_encl2 _ (3435/1024) (iadd (-42731567/200000000) (-1044656271/5000000000) (imul_py (-1056474267/5000000000) (-1056471179/5000000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-2953727/1250000000) (2953727/1250000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9769086923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1044656271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1664453701/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6614918379/10000000000) := imul_px (-1664453701/2500000000) (-6614918379/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1454592519/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-707365593/5000000000) := imul_px (-1454592519/10000000000) (-707365593/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (835546299/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3385081621/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1454592519/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-707365593/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (31276942552210224071/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (31276942552210224071/2048000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2836555/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1387/512) (4021/1048576) (by norm_num) hx3
  have hc3r : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9062609977/10000000000) := cos_encl2 _ (1387/512) (isub (-9094830147/10000000000) (-9062609977/10000000000) (imul_py (-9078753439/10000000000) (-1815737337/2000000000) pt58.1 hd3.1 (by norm_num)) (imul_px (-4019177/2500000000) (4019177/2500000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (845443339/2000000000) := sin_encl2 _ (1387/512) (iadd (4157556833/10000000000) (845443339/2000000000) (imul_nn (4192371351/10000000000) (4192402177/10000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-17407259/5000000000) (17407259/5000000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9062609977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (845443339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4944718023/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2442544509/5000000000) := imul_px (-4944718023/10000000000) (-2442544509/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2241080139/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1149136061/5000000000) := imul_nn (2241080139/10000000000) (1149136061/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1602532827/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1500007397/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (39324381/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (110442617/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (39467107313876174781/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (39467107313876174781/2048000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (110491/262144) (112997/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (873/2048) (1253/262144) (by norm_num) hx4
  have hc4r : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (912490889/1000000000) := cos_encl2 _ (873/2048) (isub (2271319499/2500000000) (912490889/1000000000) (imul_nn (9105041437/10000000000) (9105145449/10000000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-19763441/10000000000) (19763441/10000000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4178291331/10000000000) := sin_encl2 _ (873/2048) (iadd (4091202263/10000000000) (4178291331/10000000000) (imul_nn (206736159/500000000) (2067385207/5000000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-43520917/10000000000) (43520917/10000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (912490889/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4178291331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4165616999/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4229349249/10000000000) := imul_nn (4165616999/10000000000) (4229349249/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (187582391/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1936616959/10000000000) := imul_nn (187582391/1000000000) (1936616959/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (640771043/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (682335463/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (266231153/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (564031579/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (91639785296032095813/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (91639785296032095813/4096000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1847295/524288) (1852929/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7227/2048) (2817/524288) (by norm_num) hx5
  have hc5r : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-461960833/500000000) := cos_encl2 _ (7227/2048) (isub (-2319982127/2500000000) (-461960833/500000000) (imul_py (-4629819707/5000000000) (-4629752877/5000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-10144547/5000000000) (10144547/5000000000) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931578217/2500000000) := sin_encl2 _ (7227/2048) (iadd (-1912935741/5000000000) (-931578217/2500000000) (imul_py (-3776119429/10000000000) (-3776064921/10000000000) pt60.2 hd5.1 (by norm_num)) (imul_nx (-49752053/10000000000) (49752053/10000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-461960833/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-931578217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3800448799/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3736494431/10000000000) := imul_px (-3800448799/10000000000) (-3736494431/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-783412753/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-376745881/2500000000) := imul_px (-783412753/5000000000) (-376745881/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1237364627/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1007152579/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (136935753/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1313174371/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (102020992418323042619/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (102020992418323042619/4096000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6352179/1048576) (6364877/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12419/2048) (6349/1048576) (by norm_num) hx6
  have hc6r : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (488692009/500000000) := cos_encl2 _ (12419/2048) (isub (4873663157/5000000000) (488692009/500000000) (imul_nn (4880246893/5000000000) (2440168177/2500000000) pt61.1 hd6.1 (by norm_num)) (imul_nx (-822967/625000000) (822967/625000000) pt61.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057774271/5000000000) := sin_encl2 _ (12419/2048) (iadd (-2233787777/10000000000) (-1057774271/5000000000) (imul_py (-543672023/2500000000) (-2174648227/10000000000) pt61.2 hd6.1 (by norm_num)) (imul_px (-11819937/2000000000) (11819937/2000000000) pt61.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (488692009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057774271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1778874317/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (144708693/400000000) := imul_nn (1778874317/5000000000) (144708693/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-165364127/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-772169689/10000000000) := imul_px (-165364127/2000000000) (-772169689/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2320384007/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1305282373/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (268665389/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (270502341/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (110798177977007285881/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (110798177977007285881/4096000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (251295/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (985/512) (865/131072) (by norm_num) hx7
  have hc7r : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848860637/2500000000) := cos_encl2 _ (985/512) (isub (-140774659/400000000) (-848860637/2500000000) (imul_py (-3457442157/10000000000) (-1728683433/5000000000) pt62.1 hd7.1 (by norm_num)) (imul_px (-30962159/5000000000) (30962159/5000000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4703052569/5000000000) := sin_encl2 _ (985/512) (iadd (4680133267/5000000000) (4703052569/5000000000) (imul_nn (9383083669/10000000000) (9383288003/10000000000) pt62.2 hd7.1 (by norm_num)) (imul_nx (-4563427/2000000000) (4563427/2000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-848860637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4703052569/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-239182481/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-35512283/312500000) := imul_px (-239182481/2000000000) (-35512283/312500000) hp7 hc7 (by norm_num)
  have hi7 : (3132711493/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1598139593/5000000000) := imul_nn (3132711493/10000000000) (1598139593/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (562235801/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (147417169/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1700688441/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (934320967/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (118401321941654944039/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (118401321941654944039/4096000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1978573/524288) (1985843/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7743/2048) (3635/524288) (by norm_num) hx8
  have hc8r : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998045701/1250000000) := cos_encl2 _ (7743/2048) (isub (-201681893/250000000) (-998045701/1250000000) (imul_py (-1605183423/2000000000) (-8025724213/10000000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-8271721/2000000000) (8271721/2000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5909498697/10000000000) := sin_encl2 _ (7743/2048) (iadd (-376308303/625000000) (-5909498697/10000000000) (imul_py (-298264373/500000000) (-1193028817/2000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-13911347/2500000000) (13911347/2500000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-998045701/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5909498697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2545624763/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2478860659/10000000000) := imul_px (-2545624763/10000000000) (-2478860659/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1899902307/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1834688509/10000000000) := imul_px (-1899902307/10000000000) (-1834688509/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1421153161/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1004688969/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (60058983/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1902595359/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (31276942552223433919/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (31276942552223433919/1024000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5673997/1048576) (5689331/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11097/2048) (7667/1048576) (by norm_num) hx9
  have hc9r : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6544106031/10000000000) := cos_encl2 _ (11097/2048) (isub (1608164629/2500000000) (6544106031/10000000000) (imul_nn (129765911/200000000) (6488468997/10000000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-27818517/5000000000) (27818517/5000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512308783/2000000000) := sin_encl2 _ (11097/2048) (iadd (-7656632369/10000000000) (-1512308783/2000000000) (imul_py (-1521837969/2000000000) (-7608986439/10000000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-11860631/2500000000) (11860631/2500000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6544106031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512308783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1869084039/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1934390527/10000000000) := imul_nn (1869084039/10000000000) (1934390527/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-452649057/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2197094873/10000000000) := imul_px (-452649057/2000000000) (-2197094873/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (223965439/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (464850779/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-76177071/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-147249757/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (13110689260993469029/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (13110689260993469029/409600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (621195/1048576) (637301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1229/2048) (8053/1048576) (by norm_num) hx10
  have hc10r : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8296175091/10000000000) := cos_encl2 _ (1229/2048) (isub (820919093/1000000000) (8296175091/10000000000) (imul_nn (8252561319/10000000000) (4126402351/5000000000) pt65.1 hd10.1 (by norm_num)) (imul_px (-43370389/10000000000) (43370389/10000000000) pt65.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2855305869/5000000000) := sin_encl2 _ (1229/2048) (iadd (2791841559/5000000000) (2855305869/5000000000) (imul_nn (5647064157/10000000000) (5647230699/10000000000) pt65.2 hd10.1 (by norm_num)) (imul_px (-63381039/10000000000) (63381039/10000000000) pt65.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8296175091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2855305869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1124009803/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (115654001/500000000) := imul_nn (1124009803/5000000000) (115654001/500000000) hp10 hc10 (by norm_num)
  have hi10 : (764522913/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (398047949/2500000000) := imul_nn (764522913/5000000000) (398047949/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (673987621/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1621390789/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (191818779/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (648846141/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (68266879468906547263/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (68266879468906547263/2048000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2010395/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3943/2048) (8421/1048576) (by norm_num) hx11
  have hc11r : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697878071/5000000000) := cos_encl2 _ (3943/2048) (isub (-3546498907/10000000000) (-1697878071/5000000000) (imul_py (-1735591747/5000000000) (-694214311/2000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-75315413/10000000000) (75315413/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9406090023/10000000000) := sin_encl2 _ (3943/2048) (iadd (9350034201/10000000000) (9406090023/10000000000) (imul_nn (9377910899/10000000000) (375128533/400000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-13938349/5000000000) (13938349/5000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1697878071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9406090023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-58618209/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-110169889/1250000000) := imul_px (-58618209/625000000) (-110169889/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (242677551/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (99499711/400000000) := imul_nn (242677551/1000000000) (99499711/400000000) hp11 hs11 (by norm_num)
  have hS11 : (87902957/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1180711233/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1597025313/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3785185057/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (141488099732225580157/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (141488099732225580157/4096000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1639477/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6421/2048) (4299/524288) (by norm_num) hx12
  have hc12r : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998943179/10000000000) := cos_encl2 _ (6421/2048) (isub (-5000159429/5000000000) (-9998943179/10000000000) (imul_py (-9999799103/10000000000) (-4999731467/5000000000) pt67.1 hd12.1 (by norm_num)) (imul_px (-103951/2000000000) (103951/2000000000) pt67.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817279/125000000) := sin_encl2 _ (6421/2048) (iadd (-9305177/5000000000) (1817279/125000000) (imul_nn (63384917/10000000000) (63387049/10000000000) pt67.2 hd12.1 (by norm_num)) (imul_nx (-81995271/10000000000) (81995271/10000000000) pt67.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9998943179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1817279/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1260015013/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2471237057/10000000000) := imul_px (-1260015013/5000000000) (-2471237057/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1172429/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (36635613/10000000000) := imul_px (-1172429/2500000000) (36635613/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-380985443/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-109814591/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (318936091/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (382182067/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (146045651464449046461/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (146045651464449046461/4096000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1111341/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (2175/512) (2259/262144) (by norm_num) hx13
  have hc13r : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4401130763/10000000000) := cos_encl2 _ (2175/512) (isub (-4555396237/10000000000) (-4401130763/10000000000) (imul_py (-4478346641/10000000000) (-4478180359/10000000000) pt68.1 hd13.1 (by norm_num)) (imul_nx (-19262399/2500000000) (19262399/2500000000) pt68.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-556390011/625000000) := sin_encl2 _ (2175/512) (iadd (-8979755581/10000000000) (-556390011/625000000) (imul_py (-8941163871/10000000000) (-4470415943/5000000000) pt68.2 hd13.1 (by norm_num)) (imul_nx (-3859171/1000000000) (3859171/1000000000) pt68.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4401130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-556390011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-549042537/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1039850489/10000000000) := imul_px (-549042537/5000000000) (-1039850489/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2164583509/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-525830707/2500000000) := imul_px (-2164583509/10000000000) (-525830707/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-46501399/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-28741627/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1024777401/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (859248921/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (1878316066136372081/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (1878316066136372081/51200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2762961/524288) (2772271/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10811/2048) (4655/524288) (by norm_num) hx14
  have hc14r : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (170033239/312500000) := cos_encl2 _ (10811/2048) (isub (1322752537/2500000000) (170033239/312500000) (imul_nn (2682965571/5000000000) (2683071327/5000000000) pt69.1 hd14.1 (by norm_num)) (imul_nx (-37460497/5000000000) (37460497/5000000000) pt69.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4195149823/5000000000) := sin_encl2 _ (10811/2048) (iadd (-2121480269/2500000000) (-4195149823/5000000000) (imul_py (-4219138331/5000000000) (-421897203/500000000) pt69.2 hd14.1 (by norm_num)) (imul_px (-23822207/5000000000) (23822207/5000000000) pt69.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (170033239/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4195149823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (299765279/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (50350203/400000000) := imul_nn (299765279/2500000000) (50350203/400000000) hp14 hc14 (by norm_num)
  have hi14 : (-392632651/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-475357341/2500000000) := imul_px (-392632651/2000000000) (-475357341/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-165248711/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (21817999/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-469192927/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-91465761/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp105 rp106 h1 h2
  have hx15r : (154193670400505269469/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (154193670400505269469/4096000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3265641/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12775/2048) (4759/524288) (by norm_num) hx15
  have hc15r : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249227291/1250000000) := cos_encl2 _ (12775/2048) (isub (9985169023/10000000000) (1249227291/1250000000) (imul_nn (312165247/312500000) (9989699447/10000000000) pt70.1 hd15.1 (by norm_num)) (imul_nx (-4118881/10000000000) (4118881/10000000000) pt70.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363071601/10000000000) := sin_encl2 _ (12775/2048) (iadd (-272222371/5000000000) (-363071601/10000000000) (imul_py (-453767519/10000000000) (-56718603/1250000000) pt70.2 hd15.1 (by norm_num)) (imul_px (-90677223/10000000000) (90677223/10000000000) pt70.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1249227291/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363071601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2176726323/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1112599013/5000000000) := imul_nn (2176726323/10000000000) (1112599013/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-60612337/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-15829627/2000000000) := imul_px (-60612337/5000000000) (-15829627/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1515731479/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2334288021/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-33112829/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-262079657/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (78934214627778712319/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (78934214627778712319/2048000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (883773/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1745/2048) (9667/1048576) (by norm_num) hx16
  have hc16r : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6653796923/10000000000) := cos_encl2 _ (1745/2048) (isub (6514744209/10000000000) (6653796923/10000000000) (imul_nn (3292065329/5000000000) (3292205237/5000000000) pt71.1 hd16.1 (by norm_num)) (imul_px (-69386449/10000000000) (69386449/10000000000) pt71.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1896756463/2500000000) := sin_encl2 _ (1745/2048) (iadd (3732650207/5000000000) (1896756463/2500000000) (imul_nn (7526003211/10000000000) (1505264611/2000000000) pt71.2 hd16.1 (by norm_num)) (imul_px (-60702797/10000000000) (60702797/10000000000) pt71.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6653796923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1896756463/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1369555409/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1429418809/10000000000) := imul_nn (1369555409/10000000000) (1429418809/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1569385111/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (814951041/5000000000) := imul_nn (1569385111/10000000000) (814951041/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (360660861/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (376370683/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (509774583/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (54712897/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (40330083649290840041/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (40330083649290840041/1024000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1767617/1048576) (1787711/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (217/128) (10047/1048576) (by norm_num) hx17
  have hc17r : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146815817/10000000000) := cos_encl2 _ (217/128) (isub (-41781891/312500000) (-1146815817/10000000000) (imul_py (-124194667/1000000000) (-1241889659/10000000000) pt72.1 hd17.1 (by norm_num)) (imul_px (-47536921/5000000000) (47536921/5000000000) pt72.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986895703/2000000000) := sin_encl2 _ (217/128) (iadd (9910223447/10000000000) (1986895703/2000000000) (imul_nn (9922123241/10000000000) (9922578721/10000000000) pt72.2 hd17.1 (by norm_num)) (imul_nx (-5949897/5000000000) (5949897/5000000000) pt72.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1146815817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1986895703/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-277730579/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-116502669/5000000000) := imul_px (-277730579/10000000000) (-116502669/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2013518591/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (257953079/1250000000) := imul_nn (2013518591/10000000000) (257953079/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2607556309/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (882675373/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1261646587/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3431447057/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp111 rp112 h1 h2
  have hx18r : (20571859690349519917/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4116322939009097999/102400000000000000) := imul_nn (20571859690349519917/512000000000000000) (4116322939009097999/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (650151/262144) (655193/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (5099/2048) (2521/262144) (by norm_num) hx18
  have hc18r : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1972735133/2500000000) := cos_encl2 _ (5099/2048) (isub (-8007990441/10000000000) (-1972735133/2500000000) (imul_py (-7949649291/10000000000) (-3974640841/5000000000) pt73.1 hd18.1 (by norm_num)) (imul_px (-1166823/200000000) (1166823/200000000) pt73.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1228600899/2000000000) := sin_encl2 _ (5099/2048) (iadd (1497455691/2500000000) (1228600899/2000000000) (imul_nn (1516568341/2500000000) (1213310779/2000000000) pt73.2 hd18.1 (by norm_num)) (imul_nx (-382253/50000000) (382253/50000000) pt73.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8007990441/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1972735133/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1497455691/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1228600899/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1611535659/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-776260869/5000000000) := imul_px (-1611535659/10000000000) (-776260869/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1178481831/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1236224103/10000000000) := imul_nn (1178481831/10000000000) (1236224103/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (19920413/200000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (989089877/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (740355001/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (116691779/250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp113 rp114 h1 h2
  have hx19r : (167653411034704347561/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10483306930452903911/256000000000000000) := imul_nn (167653411034704347561/4096000000000000000) (10483306930452903911/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (847221/262144) (852363/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6639/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9939655023/10000000000) := cos_encl2 _ (6639/2048) (isub (-4979868429/5000000000) (-9939655023/10000000000) (imul_py (-9949935209/10000000000) (-310920521/312500000) pt74.1 hd19.1 (by norm_num)) (imul_nx (-9801649/10000000000) (9801649/10000000000) pt74.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90176157/1000000000) := sin_encl2 _ (6639/2048) (iadd (-1096979341/10000000000) (-90176157/1000000000) (imul_py (-999394489/10000000000) (-499673211/5000000000) pt74.2 hd19.1 (by norm_num)) (imul_nx (-24396213/2500000000) (24396213/2500000000) pt74.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4979868429/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9939655023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1096979341/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-90176157/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-972544771/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-948510339/5000000000) := imul_px (-972544771/5000000000) (-948510339/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-107117441/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-172104599/10000000000) := imul_px (-107117441/5000000000) (-172104599/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-237267223/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (20289769/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3487540123/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4495566561/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp115 rp116 h1 h2
  have hx20r : (170573999923837057011/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85327442347663846421/2048000000000000000) := imul_nn (170573999923837057011/4096000000000000000) (85327442347663846421/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4136101/1048576) (4157275/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8099/2048) (10587/1048576) (by norm_num) hx20
  have hc20r : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3399779229/5000000000) := cos_encl2 _ (8099/2048) (isub (-1736645367/2500000000) (-3399779229/5000000000) (imul_py (-6873245129/10000000000) (-6872894797/10000000000) pt75.1 hd20.1 (by norm_num)) (imul_nx (-73336339/10000000000) (73336339/10000000000) pt75.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7193738473/10000000000) := sin_encl2 _ (8099/2048) (iadd (-293316033/400000000) (-7193738473/10000000000) (imul_py (-7263504761/10000000000) (-7263134537/10000000000) pt75.2 hd20.1 (by norm_num)) (imul_nx (-2168627/312500000) (2168627/312500000) pt75.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1736645367/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3399779229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-293316033/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7193738473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-329644937/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-630407047/5000000000) := imul_px (-329644937/2500000000) (-630407047/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1391909757/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1333905269/10000000000) := imul_px (-1391909757/10000000000) (-1333905269/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3543201/15625000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-589827509/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1047815183/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (790415323/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (51609907/1000000000) (201962457/2000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (14565807789/5000000000) (21985741841/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-329644937/125000000) (-630407047/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (409514961/1250000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (19765014087/10000000000) := iadd (409514961/1250000000) (19765014087/10000000000) (iadd (3705964331/1250000000) (44981295967/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-31537810651/10000000000) (-8199264779/5000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-281585459/2000000000) (-183367657/2000000000) hM hI20 (by norm_num)
  have f3 := icmul (-1391909757/500000000) (-1333905269/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (-1971433493/5000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (12847592877/10000000000) := isub (-1971433493/5000000000) (12847592877/10000000000) (isub (-15310486183/5000000000) (-14990602263/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (275803083/5000000000) (117436009/2000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-19358283989/10000000000) (-18542781277/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-18806677823/10000000000) (-1122225077/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9169215567/5000000000) (-17526731859/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (116716711/2000000000) (309917407/5000000000) hM hi20 (by norm_num)
  have hYI := isub (-4739566487/2500000000) (-9055157707/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-484187551141/2500000000) (-386967795491/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3801088333/2500000000) (3476928711/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (243947225239/10000000000) (63843989917/2500000000) hw hr20 (by norm_num)
  have g2 := imul_px (-2419785499/10000000000) (-1014058351/5000000000) hwi hi20 (by norm_num)
  have hZ := iadd (12076371987/500000000) (126673921483/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-573075973/2500000000) (-1916986297/10000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (258089190669/10000000000) (269578150661/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-271870454553/10000000000) (-130003088483/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3315071159/2500000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (7555992253/2500000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (99487429/250000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (21243366781/10000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3315071159/2500000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (99487429/250000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (71/128) (9/16) (28483/2048) (1592301/8388608) (3315071159/2500000000) (99487429/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt117.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt117.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt117.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt117.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-835872217/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-332179009/500000000) := imul_px (-835872217/1250000000) (-332179009/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-747731121/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-290913723/2000000000) := imul_px (-747731121/5000000000) (-290913723/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (414127783/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (167820991/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-747731121/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-290913723/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt118.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt118.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt118.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt118.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-78183087/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4944085993/10000000000) := imul_px (-78183087/156250000) (-4944085993/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2224533297/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (228120733/1000000000) := imul_nn (2224533297/10000000000) (228120733/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-211336913/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1587666173/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (145814211/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (165327743/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt119.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt119.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt119.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt119.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4193922529/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (851652499/2000000000) := imul_nn (4193922529/10000000000) (851652499/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (96681071/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1994767517/10000000000) := imul_nn (96681071/500000000) (1994767517/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (100129089/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1335298161/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (106507699/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (352675779/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt120.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt120.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt120.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt120.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-119747703/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3766511169/10000000000) := imul_px (-119747703/312500000) (-3766511169/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1628225969/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1566285811/10000000000) := imul_px (-1628225969/10000000000) (-1566285811/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1328699271/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1095914847/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (517233253/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1255120421/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt121.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt121.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt121.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt121.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (226088389/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3677696897/10000000000) := imul_nn (226088389/625000000) (3677696897/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-159040531/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-148188593/2000000000) := imul_px (-159040531/2000000000) (-148188593/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2288714953/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (51635641/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (239263851/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (32136091/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt122.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt122.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt122.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt122.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1256680211/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-239171633/2000000000) := imul_px (-1256680211/10000000000) (-239171633/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1582333131/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1614753613/5000000000) := imul_nn (1582333131/5000000000) (1614753613/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (516017371/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (277184777/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3403930113/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1871842341/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt123.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt123.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt123.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt123.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2561095163/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-498663829/2000000000) := imul_px (-2561095163/10000000000) (-498663829/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-30714979/156250000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1899453709/10000000000) := imul_px (-30714979/156250000) (-1899453709/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1529060421/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-55369763/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1438171457/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1844230973/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt124.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt124.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt124.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt124.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1934023641/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1000676029/5000000000) := imul_nn (1934023641/10000000000) (1000676029/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-284272033/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-110311861/500000000) := imul_px (-284272033/1250000000) (-110311861/500000000) hp9 hs9 (by norm_num)
  have hS9 : (20248161/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (446978399/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-836004807/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-362006247/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt125.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt125.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt125.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt125.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2264397451/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2330871199/10000000000) := imul_nn (2264397451/10000000000) (2330871199/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1591538621/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1656275961/10000000000) := imul_nn (1591538621/10000000000) (1656275961/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2669360671/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3224827997/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (377766907/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (647134857/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt126.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt126.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt126.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt126.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-996254421/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-117229289/1250000000) := imul_px (-996254421/10000000000) (-117229289/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2457172757/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2519519429/10000000000) := imul_nn (2457172757/10000000000) (2519519429/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (267697/1600000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (457398737/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3212706571/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3813789143/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt127.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt127.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt127.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt127.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1284717377/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2519507227/10000000000) := imul_px (-1284717377/5000000000) (-2519507227/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-47983881/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-4660389/10000000000) := imul_px (-47983881/10000000000) (-4660389/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-112041063/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-116256771/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (316472269/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1904564377/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1082434417/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1024047191/10000000000) := imul_px (-1082434417/10000000000) (-1024047191/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2226428117/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-135280591/625000000) := imul_px (-2226428117/10000000000) (-135280591/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-1978762921/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1256560733/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (938294573/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (822319649/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (628746597/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1318565443/10000000000) := imul_nn (628746597/5000000000) (1318565443/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1982354747/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-959651277/5000000000) := imul_px (-1982354747/10000000000) (-959651277/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-721269727/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6200471/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-522030087/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-34332907/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt130.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt130.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt130.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt130.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (445020509/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (142118327/625000000) := imul_nn (445020509/2000000000) (142118327/625000000) hp15 hc15 (by norm_num)
  have hi15 : (-41298023/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-40801833/10000000000) := imul_px (-41298023/5000000000) (-40801833/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (751916409/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1167948971/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-56332811/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-315465089/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt131.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt131.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt131.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt131.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1368849593/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1430277081/10000000000) := imul_nn (1368849593/10000000000) (1430277081/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1629812049/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (338405101/2000000000) := imul_nn (1629812049/10000000000) (338405101/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2872682411/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3766175023/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (503155829/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (43017513/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161473328117846927223/4096000000000000000) := imul_nn (20174603919681606577/512000000000000000) (161473328117846927223/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28235/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (1755/1024) (155/16384) (by norm_num) hx17
  have hc17r : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333032741/2500000000) := cos_encl2 _ (1755/1024) (isub (-759735287/5000000000) (-333032741/2500000000) (imul_py (-1425832673/10000000000) (-285153773/2000000000) pt132.1 hd17.1 (by norm_num)) (imul_px (-93637901/10000000000) (93637901/10000000000) pt132.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911317123/10000000000) := sin_encl2 _ (1755/1024) (iadd (9883896157/10000000000) (9911317123/10000000000) (imul_nn (395895407/400000000) (1979565621/2000000000) pt132.2 hd17.1 (by norm_num)) (imul_nx (-6744509/5000000000) (6744509/5000000000) pt132.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-333032741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9911317123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-322694009/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-276714507/10000000000) := imul_px (-322694009/10000000000) (-276714507/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2053114541/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (526223197/2500000000) := imul_nn (2053114541/10000000000) (526223197/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1274994201/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (872365129/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (255627037/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (870363301/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8236547879891357029/204800000000000000) := imul_nn (10290807347516208149/256000000000000000) (8236547879891357029/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310281/524288) (1320375/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2569/1024) (5047/524288) (by norm_num) hx18
  have hc18r : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80064213/100000000) := cos_encl2 _ (2569/1024) (isub (-4060328677/5000000000) (-80064213/100000000) (imul_py (-8063726139/10000000000) (-1612670503/2000000000) pt133.1 hd18.1 (by norm_num)) (imul_px (-11386243/2000000000) (11386243/2000000000) pt133.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1198340549/2000000000) := sin_encl2 _ (2569/1024) (iadd (5836179601/10000000000) (1198340549/2000000000) (imul_nn (2956902081/5000000000) (739259773/1250000000) pt133.2 hd18.1 (by norm_num)) (imul_nx (-77624561/10000000000) (77624561/10000000000) pt133.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-80064213/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1198340549/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-208941359/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-201402187/1250000000) := imul_px (-208941359/1250000000) (-201402187/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (1174476627/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (19270523/156250000) := imul_nn (1174476627/10000000000) (19270523/156250000) hp18 hs18 (by norm_num)
  have hS18 : (87845753/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (93912151/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3730746997/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1178691669/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20976551342460497581/512000000000000000) := imul_nn (83866455443570908017/2048000000000000000) (20976551342460497581/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (852309/262144) (857515/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6679/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916178513/10000000000) := cos_encl2 _ (6679/2048) (isub (-9940370593/10000000000) (-9916178513/10000000000) (imul_py (-9928519287/10000000000) (-9928029819/10000000000) pt134.1 hd19.1 (by norm_num)) (imul_nx (-5925653/5000000000) (5925653/5000000000) pt134.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1094880561/10000000000) := sin_encl2 _ (6679/2048) (iadd (-161514123/1250000000) (-1094880561/10000000000) (imul_py (-1193526193/10000000000) (-149183419/1250000000) pt134.2 hd19.1 (by norm_num)) (imul_nx (-98586791/10000000000) (98586791/10000000000) pt134.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9916178513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1094880561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1986481381/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1936579847/10000000000) := imul_px (-1986481381/10000000000) (-1936579847/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-258215563/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-213824673/10000000000) := imul_px (-258215563/10000000000) (-213824673/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1108023851/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-58336827/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1736265717/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4500942003/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85327442347611494667/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170735769466713674791/4096000000000000000) := imul_nn (85327442347611494667/2048000000000000000) (170735769466713674791/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2078631/524288) (2089049/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (2035/512) (5209/524288) (by norm_num) hx20
  have hc20r : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6652615379/10000000000) := cos_encl2 _ (2035/512) (isub (-6799983813/10000000000) (-6652615379/10000000000) (imul_py (-840808199/1250000000) (-8407667/12500000) pt135.1 hd20.1 (by norm_num)) (imul_nx (-73518221/10000000000) (73518221/10000000000) pt135.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7332444021/10000000000) := sin_encl2 _ (2035/512) (iadd (-746646921/1000000000) (-7332444021/10000000000) (imul_py (-924954903/1250000000) (-7399274007/10000000000) pt135.2 hd20.1 (by norm_num)) (imul_nx (-33414993/5000000000) (33414993/5000000000) pt135.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6652615379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7332444021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-264263659/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-631388991/5000000000) := imul_px (-264263659/2000000000) (-631388991/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-145082439/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1391820861/10000000000) := imul_px (-145082439/1000000000) (-1391820861/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1214671073/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1321114809/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (505426761/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1554560571/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp77 rp78 h1 h2
  have hx21r : (86717132593649426323/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1084477920582638561/25600000000000000) := imul_nn (86717132593649426323/2048000000000000000) (1084477920582638561/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4868783/1048576) (4889937/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4765/1024) (10577/1048576) (by norm_num) hx21
  have hc21r : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244809499/5000000000) := cos_encl2 _ (4765/1024) (isub (-138207491/2000000000) (-244809499/5000000000) (imul_py (-147585811/2500000000) (-590313209/10000000000) pt136.1 hd21.1 (by norm_num)) (imul_nx (-100694211/10000000000) (100694211/10000000000) pt136.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9976096881/10000000000) := sin_encl2 _ (4765/1024) (iadd (-312141073/312500000) (-9976096881/10000000000) (imul_py (-1996511907/2000000000) (-4991025841/5000000000) pt136.2 hd21.1 (by norm_num)) (imul_nx (-5954801/10000000000) (5954801/10000000000) pt136.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-244809499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9976096881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-65370717/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-90456419/10000000000) := imul_px (-65370717/5000000000) (-90456419/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-944892837/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-230383729/1250000000) := imul_px (-944892837/5000000000) (-230383729/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-128004179/500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-352892807/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13192137/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (126605131/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp138 rp139 h1 h2
  have hx22r : (88042162198978055159/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176167782544301626509/4096000000000000000) := imul_nn (88042162198978055159/2048000000000000000) (176167782544301626509/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5546943/1048576) (5568577/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10855/2048) (10817/1048576) (by norm_num) hx22
  have hc22r : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2816010243/5000000000) := cos_encl2 _ (10855/2048) (isub (5460047223/10000000000) (2816010243/5000000000) (imul_nn (5545886301/10000000000) (173318169/312500000) pt137.1 hd22.1 (by norm_num)) (imul_nx (-42919539/5000000000) (42919539/5000000000) pt137.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263393341/10000000000) := sin_encl2 _ (10855/2048) (iadd (-2094565937/2500000000) (-8263393341/10000000000) (imul_py (-4160524961/5000000000) (-8320607167/10000000000) pt137.2 hd22.1 (by norm_num)) (imul_px (-28606913/5000000000) (28606913/5000000000) pt137.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5460047223/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (2816010243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2094565937/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8263393341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (245759901/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (64924297/625000000) := imul_nn (245759901/2500000000) (64924297/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-6036387/39062500) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1487760561/10000000000) := imul_px (-6036387/39062500) (-1487760561/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-197130497/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-93195619/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-706696851/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-221709251/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp141 rp142 h1 h2
  have hx23r : (44654140876141545749/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178701221848501168671/4096000000000000000) := imul_nn (44654140876141545749/1024000000000000000) (178701221848501168671/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6195451/1048576) (6217477/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6061/1024) (11013/1048576) (by norm_num) hx23
  have hc23r : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381362899/10000000000) := cos_encl2 _ (6061/1024) (isub (4653008617/5000000000) (9381362899/10000000000) (imul_nn (1868686477/2000000000) (2335986937/2500000000) pt140.1 hd23.1 (by norm_num)) (imul_nx (-37415151/10000000000) (37415151/10000000000) pt140.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-866014571/2500000000) := sin_encl2 _ (6061/1024) (iadd (-1830265141/5000000000) (-866014571/2500000000) (imul_py (-142495701/400000000) (-3562196041/10000000000) pt140.2 hd23.1 (by norm_num)) (imul_px (-98137757/10000000000) (98137757/10000000000) pt140.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4653008617/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9381362899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1830265141/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-866014571/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (817335079/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (5277417/31250000) := imul_nn (817335079/5000000000) (5277417/31250000) hp23 hc23 (by norm_num)
  have hi23 : (-329472721/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-121697447/2000000000) := imul_px (-329472721/5000000000) (-121697447/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (28813091/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (328997741/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-259042393/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-415098243/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-298154203/5000000000) (-25661659/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-28835162313/10000000000) (-11546135991/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (18798706817/5000000000) (121380591/31250000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1633188583/2000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (2726999147/1000000000) := iadd (1633188583/2000000000) (2726999147/1000000000) (iadd (-29431470719/10000000000) (-231435953/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (400724253/5000000000) (1831110181/1000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (46212109/1250000000) (37561147/400000000) hM hI23 (by norm_num)
  have f3 := icmul (-7577872583/5000000000) (-2799041281/2000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (3464406559/2500000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (4137143763/1250000000) := isub (3464406559/2500000000) (4137143763/1250000000) (isub (-137580169/10000000000) (8970702469/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-153045093/2000000000) (-363969527/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-458438447/500000000) (-169253339/200000000) hT hi23 (by norm_num)
  have hY := iadd (-1986798881/2000000000) (-2297651501/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (22734526421/10000000000) (23498111491/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (270966971/10000000000) (149292327/5000000000) hM hi23 (by norm_num)
  have hYI := isub (22435941767/10000000000) (580678613/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1938592720629/10000000000) (-484170156121/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (6519241333/5000000000) (15218772889/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-163692194879/5000000000) (-158291701121/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-1002834103/10000000000) (-396687513/5000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-328387223861/10000000000) (-79344194317/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2131361851/10000000000) (514021189/2000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (117844543827/10000000000) (31935670929/2500000000) hw hi23 (by norm_num)
  have hZI := isub (-25122264373/2000000000) (-57637218941/5000000000) g3 g4 (by norm_num)
  have hPR2 : (5785718567/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (15543536407/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (178894049/1000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (4292303643/2000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5785718567/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (178894049/1000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (35/64) (71/128) (56993/4096) (94379/524288) (5785718567/5000000000) (178894049/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt143.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt143.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt143.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt143.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6680223073/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1659311071/2500000000) := imul_px (-6680223073/10000000000) (-1659311071/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1523636513/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-74247069/500000000) := imul_px (-1523636513/10000000000) (-74247069/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3319776927/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (840688929/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1523636513/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-74247069/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt144.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt144.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt144.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt144.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1254958549/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4960700887/10000000000) := imul_px (-1254958549/2500000000) (-4960700887/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2188547307/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2244211451/10000000000) := imul_nn (2188547307/10000000000) (2244211451/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1700057269/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1597945171/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (332455397/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (759270071/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt145.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt145.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt145.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt145.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2087857921/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2119832323/5000000000) := imul_nn (2087857921/5000000000) (2119832323/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1973200983/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2033424683/10000000000) := imul_nn (1973200983/10000000000) (2033424683/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2475658573/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (105668779/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2638111777/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1396347377/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt146.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt146.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt146.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt146.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-476924421/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1874946293/5000000000) := imul_px (-476924421/1250000000) (-1874946293/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1667097977/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1605154351/10000000000) := imul_px (-1667097977/10000000000) (-1605154351/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-267947359/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1108173111/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4855069/50000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1187540403/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt147.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt147.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt147.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt147.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3626365317/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1843119609/5000000000) := imul_nn (3626365317/10000000000) (1843119609/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-752106421/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-698446927/10000000000) := imul_px (-752106421/10000000000) (-698446927/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1143314261/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2578066107/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (218907379/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (122273369/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt148.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt148.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt148.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt148.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-324237197/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-309139349/2500000000) := imul_px (-324237197/2500000000) (-309139349/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3148866907/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3213664719/10000000000) := imul_nn (3148866907/10000000000) (3213664719/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (494839867/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1341508711/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1683887143/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (740551639/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt149.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt149.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt149.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt149.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2534391583/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-154169657/625000000) := imul_px (-2534391583/10000000000) (-154169657/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-2000132427/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-483453247/2500000000) := imul_px (-2000132427/10000000000) (-483453247/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1544711849/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1125205801/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1367641859/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1768945207/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (491446397/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1016313231/5000000000) := imul_nn (491446397/2500000000) (1016313231/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1122905629/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2178435037/10000000000) := imul_px (-1122905629/5000000000) (-2178435037/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (421073739/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (907420661/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-878169399/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-40948983/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt151.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt151.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt151.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt151.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1119723211/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1153073303/5000000000) := imul_nn (1119723211/5000000000) (1153073303/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (406477901/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (845539951/5000000000) := imul_nn (406477901/2500000000) (845539951/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2660520161/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3213567267/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (149548441/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (160198759/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt152.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt152.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt152.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt152.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-258699903/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-976799151/10000000000) := imul_px (-258699903/2500000000) (-976799151/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1220890217/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1252048639/5000000000) := imul_nn (1220890217/5000000000) (1252048639/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1625720549/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (559192029/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3189522639/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (75713747/200000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt153.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt153.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt153.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt153.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-40140831/156250000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2518436651/10000000000) := imul_px (-40140831/156250000) (-2518436651/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-4446859/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1142197/250000000) := imul_px (-4446859/500000000) (-1142197/250000000) hp12 hs12 (by norm_num)
  have hS12 : (-188658527/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-56333707/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3100585459/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (373999947/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt154.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt154.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt154.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt154.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-261236107/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-986205759/10000000000) := imul_px (-261236107/2500000000) (-986205759/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2244144649/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1091058473/5000000000) := imul_px (-2244144649/10000000000) (-1091058473/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1988237063/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-633937147/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (85644081/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (389470631/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt155.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt155.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt155.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt155.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (129158639/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (67632201/500000000) := imul_nn (129158639/1000000000) (67632201/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-979687813/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-474102649/2500000000) := imul_px (-979687813/5000000000) (-474102649/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-696650673/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (42384863/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-34466713/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-42316009/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt156.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt156.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt156.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt156.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (556543621/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (909711/4000000) := imul_nn (556543621/2500000000) (909711/4000000) hp15 hc15 (by norm_num)
  have hi15 : (-42942183/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1363627/10000000000) := imul_px (-42942183/10000000000) (-1363627/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1529523811/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1179523613/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1145876999/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-339891699/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt157.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt157.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt157.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt157.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (26780973/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (87476019/625000000) := imul_nn (26780973/200000000) (87476019/625000000) hp16 hc16 (by norm_num)
  have hi16 : (1655101557/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1716746329/10000000000) := imul_nn (1655101557/10000000000) (1716746329/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2868572461/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (375866353/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (254612279/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (137685463/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt158.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt158.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt158.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt158.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-361353671/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-315090711/10000000000) := imul_px (-361353671/10000000000) (-315090711/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2046944423/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (524810859/2500000000) := imul_nn (2046944423/10000000000) (524810859/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (250721879/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3443572819/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2556168981/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1738049033/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt159.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt159.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt159.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt159.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-84705757/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-816936621/5000000000) := imul_px (-84705757/500000000) (-816936621/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (228626211/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (300430801/2500000000) := imul_nn (228626211/2000000000) (300430801/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (16262073/200000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1809699577/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (924825009/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (467782127/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt160.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt160.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt160.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt160.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1981935127/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1931444271/10000000000) := imul_px (-1981935127/10000000000) (-1931444271/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-295765089/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-125443369/5000000000) := imul_px (-295765089/10000000000) (-125443369/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1168831477/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-60872347/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3403534947/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1106733633/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (170735769466608921657/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (8540832711904982837/204800000000000000) := imul_nn (170735769466608921657/4096000000000000000) (8540832711904982837/204800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (130551/32768) (131209/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (2045/512) (329/32768) (by norm_num) hx20
  have hc20r : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6504736681/10000000000) := cos_encl2 _ (2045/512) (isub (-3328133461/5000000000) (-6504736681/10000000000) (imul_py (-6580667647/10000000000) (-1645083989/2500000000) pt161.1 hd20.1 (by norm_num)) (imul_nx (-3023971/400000000) (3023971/400000000) pt161.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373157227/500000000) := sin_encl2 _ (2045/512) (iadd (-1519133519/2000000000) (-373157227/500000000) (imul_py (-1882398957/2500000000) (-7529216307/10000000000) pt161.2 hd20.1 (by norm_num)) (imul_nx (-66071767/10000000000) (66071767/10000000000) pt161.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6504736681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-373157227/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-646696191/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1975533/16000000) := imul_px (-646696191/5000000000) (-1975533/16000000) hp20 hc20 (by norm_num)
  have hi20 : (-1475929183/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-354157503/2500000000) := imul_px (-1475929183/10000000000) (-354157503/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2462223859/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1356452819/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (481901441/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (75257613/250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp77 rp78 h1 h2
  have hx21r : (173516467293117359633/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (54249584187200227/1280000000000000) := imul_nn (173516467293117359633/4096000000000000000) (54249584187200227/1280000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1222455/262144) (1227721/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9571/2048) (2633/262144) (by norm_num) hx21
  have hc21r : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29000803/1000000000) := cos_encl2 _ (9571/2048) (isub (-245378273/5000000000) (-29000803/1000000000) (imul_py (-78078427/2000000000) (-390372441/10000000000) pt162.1 hd21.1 (by norm_num)) (imul_nx (-100364411/10000000000) (100364411/10000000000) pt162.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987951621/10000000000) := sin_encl2 _ (9571/2048) (iadd (-9996297931/10000000000) (-9987951621/10000000000) (imul_py (-4996188397/5000000000) (-4995936379/5000000000) pt162.2 hd21.1 (by norm_num)) (imul_nx (-3921137/10000000000) (3921137/10000000000) pt162.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-29000803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9987951621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-92849113/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-26789287/5000000000) := imul_px (-92849113/10000000000) (-26789287/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-945629149/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-922629989/5000000000) := imul_px (-945629149/5000000000) (-922629989/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-638768243/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1410031393/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (18173733/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (582522271/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp138 rp139 h1 h2
  have hx22r : (176167782544196759389/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (8812562034527116263/204800000000000000) := imul_nn (176167782544196759389/4096000000000000000) (8812562034527116263/204800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1392141/262144) (1397491/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (10897/2048) (2675/262144) (by norm_num) hx22
  have hc22r : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5799381943/10000000000) := cos_encl2 _ (10897/2048) (isub (2815809977/5000000000) (5799381943/10000000000) (imul_nn (2857676079/5000000000) (5715649739/10000000000) pt163.1 hd22.1 (by norm_num)) (imul_nx (-20933051/2500000000) (20933051/2500000000) pt163.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4073408303/5000000000) := sin_encl2 _ (10897/2048) (iadd (-4131946203/5000000000) (-4073408303/5000000000) (imul_py (-4102784057/5000000000) (-4102570449/5000000000) pt163.2 hd22.1 (by norm_num)) (imul_px (-14581073/2500000000) (14581073/2500000000) pt163.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5799381943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4073408303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (506964979/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1069657461/10000000000) := imul_nn (506964979/5000000000) (1069657461/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-762110019/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-733385907/5000000000) := imul_px (-762110019/5000000000) (-733385907/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-770571507/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-85093483/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-371968143/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-37715909/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp141 rp142 h1 h2
  have hx23r : (89350610924198122279/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (8939294009616563997/204800000000000000) := imul_nn (89350610924198122279/2048000000000000000) (8939294009616563997/204800000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1554281/262144) (1559703/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (3041/512) (2711/262144) (by norm_num) hx23
  have hc23r : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4724943181/5000000000) := cos_encl2 _ (3041/512) (isub (9379679529/10000000000) (4724943181/5000000000) (imul_nn (9414531211/10000000000) (235375867/250000000) pt164.1 hd23.1 (by norm_num)) (imul_nx (-17425841/5000000000) (17425841/5000000000) pt164.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3272485783/10000000000) := sin_encl2 _ (3041/512) (iadd (-866849969/2500000000) (-3272485783/10000000000) (imul_py (-421254117/1250000000) (-3369852723/10000000000) pt164.2 hd23.1 (by norm_num)) (imul_px (-4868347/500000000) (4868347/500000000) pt164.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4724943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3272485783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (41190237/250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1701108599/10000000000) := imul_nn (41190237/250000000) (1701108599/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-624179331/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-574836121/10000000000) := imul_px (-624179331/10000000000) (-574836121/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (53233233/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1360734667/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2112051903/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-876563393/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2950647/16777216) := rpow_mid 24 (by norm_num) rp166 rp167 h1 h2
  have hx24r : (181126821952966627993/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (9060631470324551393/204800000000000000) := imul_nn (181126821952966627993/4096000000000000000) (9060631470324551393/204800000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (124777/524288) (135831/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (509/2048) (5527/524288) (by norm_num) hx24
  have hc24r : (4833133923/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (971866937/1000000000) := cos_encl2 _ (509/2048) (isub (4833133923/5000000000) (971866937/1000000000) (imul_nn (4846099657/5000000000) (4846368951/5000000000) pt165.1 hd24.1 (by norm_num)) (imul_px (-6482867/2500000000) (6482867/2500000000) pt165.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1178763589/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2562023919/10000000000) := sin_encl2 _ (509/2048) (iadd (1178763589/5000000000) (2562023919/10000000000) (imul_nn (1229853603/5000000000) (2459843891/10000000000) pt165.2 hd24.1 (by norm_num)) (imul_px (-25545007/2500000000) (25545007/2500000000) pt165.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4833133923/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (971866937/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1178763589/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2562023919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1658336167/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (213655551/1250000000) := imul_nn (1658336167/10000000000) (213655551/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (404455229/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (450588953/10000000000) := imul_nn (404455229/10000000000) (450588953/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1764802633/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (122799163/400000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-853798337/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-10649361/250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1391084269/10000000000) (-24559021/312500000) hM hS24 (by norm_num)
  have e2 := imul_px (-23771279871/10000000000) (-5927138979/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (4975008501/1250000000) (640966653/156250000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (3659425967/2500000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (34308838141/10000000000) := iadd (3659425967/2500000000) (34308838141/10000000000) (iadd (-1258118207/500000000) (-6713027651/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4911200999/2000000000) (42736866909/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (94845871/5000000000) (773754743/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (1213365687/1250000000) (1351766859/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (648405769/500000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (32840249671/10000000000) := isub (648405769/500000000) (32840249671/10000000000) (isub (5945562563/2500000000) (42547175167/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-774501373/10000000000) (-2884679/39062500) hM hr24 (by norm_num)
  have u2 := imul_nn (2813857039/5000000000) (1568150763/2500000000) hT hi24 (by norm_num)
  have hY := iadd (970642541/2000000000) (1383531307/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1153729897/500000000) (23794217809/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-638041/31250000) (-180108969/10000000000) hM hi24 (by norm_num)
  have hYI := isub (23254706909/10000000000) (23998390929/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940427560807/10000000000) (-1938514595627/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (521786499/400000000) (15225982667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-1295572249/39062500) (-160735443209/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (263799097/5000000000) (686065959/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-6622777951/200000000) (-320784820459/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (540810889/2500000000) (2602492573/10000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-874335223/100000000) (-78404236469/10000000000) hw hi24 (by norm_num)
  have hZI := isub (3222699201/400000000) (90036014873/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2144170683/2000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (30768395607/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1248668109/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (21525521269/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2144170683/2000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1248668109/10000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (35/64) (71/128) (14255/1024) (2950647/16777216) (2144170683/2000000000) (1248668109/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt117.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt117.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt117.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt117.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1330172883/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1321540133/2000000000) := imul_px (-1330172883/2000000000) (-1321540133/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-371846483/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1446713029/10000000000) := imul_px (-371846483/2500000000) (-1446713029/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (669827117/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (678459867/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-371846483/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1446713029/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt118.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt118.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt118.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt118.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4960954917/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4901832967/10000000000) := imul_px (-4960954917/10000000000) (-4901832967/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (441104409/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2261711731/10000000000) := imul_nn (441104409/2000000000) (2261711731/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-402954833/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-23586463/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (718136113/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (407499351/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt119.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt119.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt119.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt119.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4148745427/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4212392963/10000000000) := imul_nn (4148745427/10000000000) (4212392963/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1912792373/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1973280103/10000000000) := imul_nn (1912792373/10000000000) (1973280103/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (507385219/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2702859331/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1315464243/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (557655761/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt120.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt120.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt120.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt120.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1892023421/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-232465509/625000000) := imul_px (-1892023421/5000000000) (-232465509/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-8039407/50000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-12373719/80000000) := imul_px (-8039407/50000000) (-12373719/80000000) hp5 hs5 (by norm_num)
  have hS5 : (-1247120747/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1016588813/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (511523543/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (124156393/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt121.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt121.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt121.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt121.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3567130111/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3626574769/10000000000) := imul_nn (3567130111/10000000000) (3626574769/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-6273191/80000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-730643437/10000000000) := imul_px (-6273191/80000000) (-730643437/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (580002341/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (652496489/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (238898211/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (510920493/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt122.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt122.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt122.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt122.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1237720091/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-14722697/125000000) := imul_px (-1237720091/10000000000) (-14722697/125000000) hp7 hc7 (by norm_num)
  have hi7 : (1558459819/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1590391073/5000000000) := imul_nn (1558459819/5000000000) (1590391073/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1082289273/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (358042549/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3355817849/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3691702639/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt123.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt123.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt123.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt123.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2519824909/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-153321307/625000000) := imul_px (-2519824909/10000000000) (-153321307/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-1934081833/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-373769047/2000000000) := imul_px (-1934081833/10000000000) (-373769047/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-359383909/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-255242679/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (88858501/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (455714351/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt124.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt124.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt124.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt124.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1901107693/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (983645197/5000000000) := imul_nn (1901107693/10000000000) (983645197/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-558867829/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-542172089/2500000000) := imul_px (-558867829/2500000000) (-542172089/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (463572057/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (473159839/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8137353/100000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-43228869/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt125.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt125.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt125.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt125.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2224027289/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2289316343/10000000000) := imul_nn (2224027289/10000000000) (2289316343/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (156316433/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (813373907/5000000000) := imul_nn (156316433/1000000000) (813373907/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1343799673/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3235636021/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (74942903/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (640458431/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt126.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt126.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt126.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt126.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-977764761/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-230107261/2500000000) := imul_px (-977764761/10000000000) (-230107261/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2411570087/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2472759227/10000000000) := imul_nn (2411570087/10000000000) (2472759227/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (341966917/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2315206977/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3160999117/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3753676089/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt127.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt127.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt127.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt127.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2520034549/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2471067233/10000000000) := imul_px (-2520034549/10000000000) (-2471067233/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-23530669/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1142697/2500000000) := imul_px (-23530669/5000000000) (-1142697/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-202549991/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-4870633/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3113937779/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3749105301/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1060959819/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-62733183/625000000) := imul_px (-1060959819/10000000000) (-62733183/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-545564409/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2121547747/10000000000) := imul_px (-545564409/2500000000) (-2121547747/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1871159783/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-72474449/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (931680143/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (813778777/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1231832051/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1291658369/10000000000) := imul_nn (1231832051/10000000000) (1291658369/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1941902173/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1880136141/10000000000) := imul_px (-1941902173/10000000000) (-1880136141/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-159831933/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (26413437/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-101022203/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-252578587/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp105 rp106 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt130.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt130.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt130.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt130.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (272315159/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (445258137/2000000000) := imul_nn (272315159/1250000000) (445258137/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-80866949/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-39947669/10000000000) := imul_px (-80866949/10000000000) (-39947669/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (76959677/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (235835787/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1091088979/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-18282891/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt131.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt131.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt131.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt131.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1339518211/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (699814573/5000000000) := imul_nn (1339518211/10000000000) (699814573/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (797444413/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1655768833/10000000000) := imul_nn (797444413/5000000000) (1655768833/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2878711751/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (469748377/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (503799847/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1363242577/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161473328117846927223/4096000000000000000) := imul_nn (20174603919681606577/512000000000000000) (161473328117846927223/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28235/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (1755/1024) (155/16384) (by norm_num) hx17
  have hc17r : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333032741/2500000000) := cos_encl2 _ (1755/1024) (isub (-759735287/5000000000) (-333032741/2500000000) (imul_py (-1425832673/10000000000) (-285153773/2000000000) pt132.1 hd17.1 (by norm_num)) (imul_px (-93637901/10000000000) (93637901/10000000000) pt132.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911317123/10000000000) := sin_encl2 _ (1755/1024) (iadd (9883896157/10000000000) (9911317123/10000000000) (imul_nn (395895407/400000000) (1979565621/2000000000) pt132.2 hd17.1 (by norm_num)) (imul_nx (-6744509/5000000000) (6744509/5000000000) pt132.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-333032741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9911317123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-19726859/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-27065691/1000000000) := imul_px (-19726859/625000000) (-27065691/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (25102119/125000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1029406733/5000000000) := imul_nn (25102119/125000000) (1029406733/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2563082007/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1743665053/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2511969367/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3422056043/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp111 rp112 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8236547879891357029/204800000000000000) := imul_nn (10290807347516208149/256000000000000000) (8236547879891357029/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310281/524288) (1320375/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2569/1024) (5047/524288) (by norm_num) hx18
  have hc18r : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80064213/100000000) := cos_encl2 _ (2569/1024) (isub (-4060328677/5000000000) (-80064213/100000000) (imul_py (-8063726139/10000000000) (-1612670503/2000000000) pt133.1 hd18.1 (by norm_num)) (imul_px (-11386243/2000000000) (11386243/2000000000) pt133.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1198340549/2000000000) := sin_encl2 _ (2569/1024) (iadd (5836179601/10000000000) (1198340549/2000000000) (imul_nn (2956902081/5000000000) (739259773/1250000000) pt133.2 hd18.1 (by norm_num)) (imul_nx (-77624561/10000000000) (77624561/10000000000) pt133.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-80064213/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1198340549/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-204276107/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-787621137/5000000000) := imul_px (-204276107/1250000000) (-787621137/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (71765809/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (602887997/5000000000) := imul_nn (71765809/625000000) (602887997/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (928873151/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (239010979/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3660222311/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4627832037/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp113 rp114 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20976551342460497581/512000000000000000) := imul_nn (83866455443570908017/2048000000000000000) (20976551342460497581/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (852309/262144) (857515/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6679/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916178513/10000000000) := cos_encl2 _ (6679/2048) (isub (-9940370593/10000000000) (-9916178513/10000000000) (imul_py (-9928519287/10000000000) (-9928029819/10000000000) pt134.1 hd19.1 (by norm_num)) (imul_nx (-5925653/5000000000) (5925653/5000000000) pt134.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1094880561/10000000000) := sin_encl2 _ (6679/2048) (iadd (-161514123/1250000000) (-1094880561/10000000000) (imul_py (-1193526193/10000000000) (-149183419/1250000000) pt134.2 hd19.1 (by norm_num)) (imul_nx (-98586791/10000000000) (98586791/10000000000) pt134.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9916178513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1094880561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-970653701/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-946270049/5000000000) := imul_px (-970653701/5000000000) (-946270049/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-6308589/250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-208962087/10000000000) := imul_px (-6308589/250000000) (-208962087/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1012434251/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (9773867/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3407878751/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (88377399/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp115 rp116 h1 h2
  have hx20r : (85327442347611494667/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170735769466713674791/4096000000000000000) := imul_nn (85327442347611494667/2048000000000000000) (170735769466713674791/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2078631/524288) (2089049/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (2035/512) (5209/524288) (by norm_num) hx20
  have hc20r : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6652615379/10000000000) := cos_encl2 _ (2035/512) (isub (-6799983813/10000000000) (-6652615379/10000000000) (imul_py (-840808199/1250000000) (-8407667/12500000) pt135.1 hd20.1 (by norm_num)) (imul_nx (-73518221/10000000000) (73518221/10000000000) pt135.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7332444021/10000000000) := sin_encl2 _ (2035/512) (iadd (-746646921/1000000000) (-7332444021/10000000000) (imul_py (-924954903/1250000000) (-7399274007/10000000000) pt135.2 hd20.1 (by norm_num)) (imul_nx (-33414993/5000000000) (33414993/5000000000) pt135.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6799983813/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6652615379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-746646921/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7332444021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-129075301/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-308391761/2500000000) := imul_px (-129075301/1000000000) (-308391761/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-354315829/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1359624867/10000000000) := imul_px (-354315829/2500000000) (-1359624867/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2303187261/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-121401931/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (398123087/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3059245083/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp168 rp169 h1 h2
  have hx21r : (86717132593649426323/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1084477920582638561/25600000000000000) := imul_nn (86717132593649426323/2048000000000000000) (1084477920582638561/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4868783/1048576) (4889937/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4765/1024) (10577/1048576) (by norm_num) hx21
  have hc21r : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244809499/5000000000) := cos_encl2 _ (4765/1024) (isub (-138207491/2000000000) (-244809499/5000000000) (imul_py (-147585811/2500000000) (-590313209/10000000000) pt136.1 hd21.1 (by norm_num)) (imul_nx (-100694211/10000000000) (100694211/10000000000) pt136.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9976096881/10000000000) := sin_encl2 _ (4765/1024) (iadd (-312141073/312500000) (-9976096881/10000000000) (imul_py (-1996511907/2000000000) (-4991025841/5000000000) pt136.2 hd21.1 (by norm_num)) (imul_nx (-5954801/10000000000) (5954801/10000000000) pt136.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-138207491/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-244809499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-312141073/312500000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9976096881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-63834201/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-88330279/10000000000) := imul_px (-63834201/5000000000) (-88330279/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1845366917/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-899874631/5000000000) := imul_px (-1845366917/10000000000) (-899874631/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2430855663/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1302349589/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (72624259/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1259495821/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (113955589/2000000000) (1082490413/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (2020074969/10000000000) (8762505533/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (-1340518221/5000000000) (-1854935859/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-11397941/1250000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (837628281/500000000) := iadd (-11397941/1250000000) (837628281/500000000) (iadd (1294926457/5000000000) (18607501479/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6764734219/2000000000) (-1811270671/1000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-560869233/10000000000) (-31773113/5000000000) hM hI21 (by norm_num)
  have f3 := icmul (-38752705257/10000000000) (-18897367251/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (4034609633/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (1060043389/500000000) := isub (4034609633/10000000000) (1060043389/500000000) (isub (-33760124869/10000000000) (-17551837477/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (38644497/10000000000) (3553271/625000000) hM hr21 (by norm_num)
  have u2 := imul_px (-6419250287/2500000000) (-12515199763/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-25638356651/10000000000) (-2497354719/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-888208647/5000000000) (-307118083/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (393695151/5000000000) (205441239/2500000000) hM hi21 (by norm_num)
  have hYI := isub (-10392729/40000000) (-1007931317/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1938584175707/10000000000) (-968336039781/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1521156311/1000000000) (17392883301/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (17106678511/10000000000) (12374797193/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-401203143/1250000000) (-684424987/2500000000) hwi hi21 (by norm_num)
  have hZ := iadd (13897053367/10000000000) (11005947219/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-111026081/5000000000) (-134364161/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (2723065739/78125000) (357739910367/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-357961962529/10000000000) (-348686778753/10000000000) g3 g4 (by norm_num)
  have hPR2 : (778171069/625000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (14829546367/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3622056971/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (5279070303/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (778171069/625000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3622056971/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (71/128) (9/16) (56993/4096) (774893/4194304) (778171069/625000000) (3622056971/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt143.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt143.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt143.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt143.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-664414623/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6601398987/10000000000) := imul_px (-664414623/1000000000) (-6601398987/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-757704023/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-738460881/5000000000) := imul_px (-757704023/5000000000) (-738460881/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (335585377/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3398601013/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-757704023/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-738460881/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt144.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt144.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt144.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt144.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-311058363/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4918305867/10000000000) := imul_px (-311058363/625000000) (-4918305867/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2169843597/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (278129003/1250000000) := imul_nn (2169843597/10000000000) (278129003/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-810540019/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-759852427/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (654435551/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (374055131/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt145.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt145.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt145.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt145.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4130734863/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4193995449/10000000000) := imul_nn (4130734863/10000000000) (4193995449/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1951945583/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2011520857/10000000000) := imul_nn (1951945583/10000000000) (2011520857/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (100386193/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (534858119/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1303190567/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2759631119/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt146.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt146.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt146.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt146.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3767722269/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-925759303/2500000000) := imul_px (-3767722269/10000000000) (-925759303/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-329253541/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-396274437/2500000000) := imul_px (-329253541/2000000000) (-396274437/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-314516861/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1028746617/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (960113429/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1174533371/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt147.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt147.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt147.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt147.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3575956779/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3634998347/10000000000) := imul_nn (3575956779/10000000000) (3634998347/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-92706463/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-344369059/5000000000) := imul_px (-92706463/1250000000) (-344369059/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (463577867/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (260625173/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8738469/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (485795253/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt148.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt148.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt148.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt148.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-638690559/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-243580189/2000000000) := imul_px (-638690559/5000000000) (-243580189/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1550679327/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3165178663/10000000000) := imul_nn (1550679327/5000000000) (3165178663/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1040508217/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (277670157/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3319820379/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (912743479/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt149.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt149.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt149.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt149.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1246775819/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1213482497/5000000000) := imul_px (-1246775819/5000000000) (-1213482497/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-983950847/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-475662709/2500000000) := imul_px (-983950847/5000000000) (-475662709/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1453043421/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1038614209/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (270383737/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (43708077/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (193232907/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (124877033/625000000) := imul_nn (193232907/1000000000) (124877033/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-2207589063/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-42827187/200000000) := imul_px (-2207589063/10000000000) (-42827187/200000000) hp9 hs9 (by norm_num)
  have hS9 : (479285649/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (959418319/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-427835189/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-39303627/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt151.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt151.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt151.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt151.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (549880273/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2265032541/10000000000) := imul_nn (549880273/2500000000) (2265032541/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (319384901/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1660931269/10000000000) := imul_nn (319384901/2000000000) (1660931269/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2678806741/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (161222543/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (741254127/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1267894999/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt152.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt152.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt152.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt152.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-203118917/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-191734147/2000000000) := imul_px (-203118917/2000000000) (-191734147/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (239646343/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2457623299/10000000000) := imul_nn (239646343/1000000000) (2457623299/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (415803039/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (18126241/80000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3137717557/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1862759149/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt153.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt153.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt153.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt153.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2519621083/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2470017239/10000000000) := imul_px (-2519621083/10000000000) (-2470017239/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-17445453/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-22404743/5000000000) := imul_px (-17445453/2000000000) (-22404743/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-856408927/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-102118557/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (762622573/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (920177203/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt154.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt154.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt154.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt154.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1280267/12500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-12083003/125000000) := imul_px (-1280267/12500000) (-12083003/125000000) hp13 hc13 (by norm_num)
  have hi13 : (-68738209/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1069412761/5000000000) := imul_px (-68738209/312500000) (-1069412761/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1880622527/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-585438677/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (212716901/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (154188329/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt155.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt155.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt155.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt155.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1265229521/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (165630191/1250000000) := imul_nn (1265229521/10000000000) (165630191/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1919391971/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-185771133/1000000000) := imul_px (-1919391971/10000000000) (-185771133/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-307696503/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (77082087/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1068524367/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-7895701/250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp105 rp106 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt156.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt156.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt156.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt156.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (217957077/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2226666909/10000000000) := imul_nn (217957077/1000000000) (2226666909/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-8408643/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-33377/250000000) := imul_px (-8408643/2000000000) (-33377/250000000) hp15 hs15 (by norm_num)
  have hS15 : (391044441/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2380831083/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-555283791/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-3964539/125000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt157.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt157.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt157.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt157.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (327588959/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (171203171/1250000000) := imul_nn (327588959/2500000000) (171203171/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1619636437/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (83997997/500000000) := imul_nn (1619636437/10000000000) (83997997/500000000) hp16 hs16 (by norm_num)
  have hS16 : (3593167/12500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3750456451/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (101813771/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (68139841/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt158.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt158.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt158.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt158.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-176721543/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-38524127/1250000000) := imul_px (-176721543/5000000000) (-38524127/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (2002134473/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2053287787/10000000000) := imul_nn (2002134473/10000000000) (2053287787/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1260545257/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (688452687/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2452347/9765625) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3416084607/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp111 rp112 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt159.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt159.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt159.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt159.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1656288861/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1597392163/10000000000) := imul_px (-1656288861/10000000000) (-1597392163/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (223521451/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (587445537/5000000000) := imul_nn (223521451/2000000000) (587445537/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (864801653/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (230608909/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3628810583/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4590975681/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp113 rp114 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt160.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt160.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt160.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt160.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-484216133/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-188752131/1000000000) := imul_px (-484216133/2500000000) (-188752131/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-18064949/625000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-61295331/2500000000) := imul_px (-18064949/625000000) (-61295331/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-1072062879/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-21325019/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3339771399/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4345794357/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp115 rp116 h1 h2
  have hx20r : (170735769466608921657/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (8540832711904982837/204800000000000000) := imul_nn (170735769466608921657/4096000000000000000) (8540832711904982837/204800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (130551/32768) (131209/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (2045/512) (329/32768) (by norm_num) hx20
  have hc20r : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6504736681/10000000000) := cos_encl2 _ (2045/512) (isub (-3328133461/5000000000) (-6504736681/10000000000) (imul_py (-6580667647/10000000000) (-1645083989/2500000000) pt161.1 hd20.1 (by norm_num)) (imul_nx (-3023971/400000000) (3023971/400000000) pt161.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373157227/500000000) := sin_encl2 _ (2045/512) (iadd (-1519133519/2000000000) (-373157227/500000000) (imul_py (-1882398957/2500000000) (-7529216307/10000000000) pt161.2 hd20.1 (by norm_num)) (imul_nx (-66071767/10000000000) (66071767/10000000000) pt161.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3328133461/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6504736681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1519133519/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-373157227/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1263473091/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1206146507/10000000000) := imul_px (-1263473091/10000000000) (-1206146507/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-11534299/80000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-11070881/80000000) := imul_px (-11534299/80000000) (-11070881/80000000) hp20 hs20 (by norm_num)
  have hS20 : (-233553597/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-249759309/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (237248003/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (370241779/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp168 rp169 h1 h2
  have hx21r : (173516467293117359633/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (54249584187200227/1280000000000000) := imul_nn (173516467293117359633/4096000000000000000) (54249584187200227/1280000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1222455/262144) (1227721/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9571/2048) (2633/262144) (by norm_num) hx21
  have hc21r : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29000803/1000000000) := cos_encl2 _ (9571/2048) (isub (-245378273/5000000000) (-29000803/1000000000) (imul_py (-78078427/2000000000) (-390372441/10000000000) pt162.1 hd21.1 (by norm_num)) (imul_nx (-100364411/10000000000) (100364411/10000000000) pt162.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987951621/10000000000) := sin_encl2 _ (9571/2048) (iadd (-9996297931/10000000000) (-9987951621/10000000000) (imul_py (-4996188397/5000000000) (-4995936379/5000000000) pt162.2 hd21.1 (by norm_num)) (imul_nx (-3921137/10000000000) (3921137/10000000000) pt162.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-245378273/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-29000803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9996297931/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9987951621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-90666727/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-52319233/10000000000) := imul_px (-90666727/10000000000) (-52319233/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-28856327/156250000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-180188793/1000000000) := imul_px (-28856327/156250000) (-180188793/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2426202697/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-650557889/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6397387/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (580023151/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp170 rp171 h1 h2
  have hx22r : (176167782544196759389/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (8812562034527116263/204800000000000000) := imul_nn (176167782544196759389/4096000000000000000) (8812562034527116263/204800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1392141/262144) (1397491/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (10897/2048) (2675/262144) (by norm_num) hx22
  have hc22r : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5799381943/10000000000) := cos_encl2 _ (10897/2048) (isub (2815809977/5000000000) (5799381943/10000000000) (imul_nn (2857676079/5000000000) (5715649739/10000000000) pt163.1 hd22.1 (by norm_num)) (imul_nx (-20933051/2500000000) (20933051/2500000000) pt163.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4073408303/5000000000) := sin_encl2 _ (10897/2048) (iadd (-4131946203/5000000000) (-4073408303/5000000000) (imul_py (-4102784057/5000000000) (-4102570449/5000000000) pt163.2 hd22.1 (by norm_num)) (imul_px (-14581073/2500000000) (14581073/2500000000) pt163.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2815809977/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5799381943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-4131946203/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4073408303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (494868917/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (522067973/5000000000) := imul_nn (494868917/5000000000) (522067973/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-743926439/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-715887497/5000000000) := imul_px (-743926439/5000000000) (-715887497/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1436464863/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-32122479/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-718336891/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-67932173/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp172 rp173 h1 h2
  have hx23r : (89350610924198122279/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (8939294009616563997/204800000000000000) := imul_nn (89350610924198122279/2048000000000000000) (8939294009616563997/204800000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1554281/262144) (1559703/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (3041/512) (2711/262144) (by norm_num) hx23
  have hc23r : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4724943181/5000000000) := cos_encl2 _ (3041/512) (isub (9379679529/10000000000) (4724943181/5000000000) (imul_nn (9414531211/10000000000) (235375867/250000000) pt164.1 hd23.1 (by norm_num)) (imul_nx (-17425841/5000000000) (17425841/5000000000) pt164.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3272485783/10000000000) := sin_encl2 _ (3041/512) (iadd (-866849969/2500000000) (-3272485783/10000000000) (imul_py (-421254117/1250000000) (-3369852723/10000000000) pt164.2 hd23.1 (by norm_num)) (imul_px (-4868347/500000000) (4868347/500000000) pt164.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9379679529/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4724943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-866849969/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3272485783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (803869893/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (829972321/5000000000) := imul_nn (803869893/5000000000) (829972321/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-121815049/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-70115743/1250000000) := imul_px (-121815049/2000000000) (-70115743/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (171274923/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (140296481/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2045749027/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-208163659/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-624757767/10000000000) (-37466389/5000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-14239332217/5000000000) (-11585811931/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (18489007539/5000000000) (19089363383/5000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (7874592877/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (26517982057/10000000000) := iadd (7874592877/10000000000) (26517982057/10000000000) (iadd (-29103422201/10000000000) (-11660744709/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1191585899/5000000000) (2441316329/1250000000) hT hS23 (by norm_num)
  have f2 := imul_nx (364286403/10000000000) (455498807/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-2801746127/2000000000) (-1612662089/1250000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (898341931/625000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (2073435929/625000000) := isub (898341931/625000000) (2073435929/625000000) (isub (184021773/1250000000) (19166244229/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-739194099/10000000000) (-175846539/2500000000) hM hr23 (by norm_num)
  have u2 := imul_px (-8478874627/10000000000) (-7804895587/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-4609034363/5000000000) (-8508281743/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1118529219/500000000) (11553960387/5000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (2454051/100000000) (271228821/10000000000) hM hi23 (by norm_num)
  have hYI := isub (22099355559/10000000000) (11431257837/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-388083803177/2000000000) (-387701210141/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1902346611/1250000000) (17401123047/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-161049407433/5000000000) (-38957666289/1250000000) hw hr23 (by norm_num)
  have g2 := imul_px (-1059859329/10000000000) (-426830227/5000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-64631734839/2000000000) (-156257495383/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1223391333/5000000000) (2888490097/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (27183958411/2500000000) (118186118751/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-23147867217/2000000000) (-105847343547/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5478934493/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (29994715729/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1261433819/5000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (10870896109/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5478934493/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1261433819/5000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (71/128) (9/16) (14255/1024) (1473523/8388608) (5478934493/5000000000) (1261433819/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp175 rp176 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt174.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt174.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt174.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt174.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6746515871/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6720645941/10000000000) := imul_px (-6746515871/10000000000) (-6720645941/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1570932129/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-306738177/2000000000) := imul_px (-1570932129/10000000000) (-306738177/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3253484129/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3279354059/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1570932129/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-306738177/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp178 rp179 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt177.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt177.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt177.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt177.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1024606927/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-6356039/12500000) := imul_px (-1024606927/2000000000) (-6356039/12500000) hp3 hc3 (by norm_num)
  have hi3 : (2198766239/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (561417977/2500000000) := imul_nn (2198766239/10000000000) (561417977/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-934775253/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1805477141/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (62783411/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (711981023/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp181 rp182 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt180.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt180.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt180.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt180.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4270684721/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2156841231/5000000000) := imul_nn (4270684721/10000000000) (2156841231/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (5166693/25000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1059225411/5000000000) := imul_nn (5166693/25000000) (1059225411/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (480226843/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2508205321/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (269451131/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (566086369/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp184 rp185 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt183.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt183.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt183.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt183.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3894197011/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3851400243/10000000000) := imul_px (-3894197011/10000000000) (-3851400243/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-875382937/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1698598259/10000000000) := imul_px (-875382937/5000000000) (-1698598259/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-373265699/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-671597461/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (235936359/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (565916793/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp187 rp188 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt186.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt186.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt186.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt186.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (941048521/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1899619389/5000000000) := imul_nn (941048521/2500000000) (1899619389/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-729435573/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-135762807/2000000000) := imul_px (-729435573/10000000000) (-135762807/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (283891411/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (153502741/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (214309863/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (453019551/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp190 rp191 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt189.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt189.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt189.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt189.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1378871549/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-662971367/5000000000) := imul_px (-1378871549/10000000000) (-662971367/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (20335473/62500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3296240151/10000000000) := imul_nn (20335473/62500000) (3296240151/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (892259739/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (565050561/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3467985543/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1874629851/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp193 rp194 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt192.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt192.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt192.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt192.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1295070789/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-317580699/1250000000) := imul_px (-1295070789/5000000000) (-317580699/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-525367779/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-102460771/500000000) := imul_px (-525367779/2500000000) (-102460771/500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1697881839/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-141054447/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1366514427/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (850022141/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp196 rp197 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt195.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt195.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt195.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt195.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1042781861/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2136944589/10000000000) := imul_nn (1042781861/5000000000) (2136944589/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2293641087/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-448641491/2000000000) := imul_px (-2293641087/10000000000) (-448641491/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (387681883/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (726400119/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-46356333/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-543163173/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp199 rp200 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt198.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt198.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt198.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt198.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1157910889/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2364450597/10000000000) := imul_nn (1157910889/5000000000) (2364450597/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1736270601/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1788701789/10000000000) := imul_nn (1736270601/10000000000) (1788701789/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2703503661/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (772712679/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (809143941/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (155692327/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp202 rp203 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt201.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt201.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt201.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt201.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-222996969/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-265824843/2500000000) := imul_px (-222996969/2000000000) (-265824843/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2541724563/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (129171423/500000000) := imul_nn (2541724563/10000000000) (129171423/500000000) hp11 hs11 (by norm_num)
  have hS11 : (49641213/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (126721959/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (418858563/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (957241769/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp205 rp206 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt204.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt204.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt204.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt204.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-166847707/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2641778723/10000000000) := imul_px (-166847707/625000000) (-2641778723/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-137090617/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-57209/6250000) := imul_px (-137090617/10000000000) (-57209/6250000) hp12 hs12 (by norm_num)
  have hS12 : (-67565281/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-614227379/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3213777887/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (934358169/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp208 rp209 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt207.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt207.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt207.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt207.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-52440237/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-998583647/10000000000) := imul_px (-52440237/500000000) (-998583647/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2352866877/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2311887621/10000000000) := imul_px (-2352866877/10000000000) (-2311887621/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-532462309/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-806405513/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (86091101/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (285109011/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp211 rp212 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt210.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt210.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt210.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt210.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (348713097/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (722598013/5000000000) := imul_nn (348713097/2500000000) (722598013/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-80706103/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-985815799/5000000000) := imul_px (-80706103/400000000) (-985815799/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-45937303/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-33523/2000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-231348313/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-546086543/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp214 rp215 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt213.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt213.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt213.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt213.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2347158359/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2372570263/10000000000) := imul_nn (2347158359/10000000000) (2372570263/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-18509/125000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (40950827/10000000000) := imul_px (-18509/125000000) (40950827/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1612161511/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2204955263/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-231644457/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-126283929/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp217 rp218 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt216.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt216.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt216.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt216.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (690457867/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (714906913/5000000000) := imul_nn (690457867/5000000000) (714906913/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (886368461/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1818572783/10000000000) := imul_nn (886368461/5000000000) (1818572783/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (598615449/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3634769089/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (614514637/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1313437067/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp220 rp221 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt219.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt219.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt219.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt219.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-418496781/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-372960409/10000000000) := imul_px (-418496781/10000000000) (-372960409/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (431210937/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2187684767/10000000000) := imul_nn (431210937/2000000000) (2187684767/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (160911279/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (81545217/250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1385284661/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1750560917/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp223 rp224 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt222.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt222.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt222.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt222.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-448840689/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1752108009/10000000000) := imul_px (-448840689/2500000000) (-1752108009/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (293978743/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (611867169/5000000000) := imul_nn (293978743/2500000000) (611867169/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (194804427/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1509700671/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1973242147/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1181214043/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp226 rp227 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt225.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt225.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt225.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt225.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2069561529/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1019723857/5000000000) := imul_px (-2069561529/10000000000) (-1019723857/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-87449271/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-306000937/10000000000) := imul_px (-87449271/2500000000) (-306000937/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1290343821/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-529747043/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (359668721/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (883771047/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp229 rp230 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170897539009485638689/4096000000000000000) := imul_nn (8540832711899742699/204800000000000000) (170897539009485638689/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4219629/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8221/2048) (10477/1048576) (by norm_num) hx20
  have hc20r : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6351764969/10000000000) := cos_encl2 _ (8221/2048) (isub (-1301030857/2000000000) (-6351764969/10000000000) (imul_py (-257144803/400000000) (-6428299179/10000000000) pt228.1 hd20.1 (by norm_num)) (imul_nx (-7653421/1000000000) (7653421/1000000000) pt228.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595205251/10000000000) := sin_encl2 _ (8221/2048) (iadd (-3862026297/5000000000) (-7595205251/10000000000) (imul_py (-7659820099/10000000000) (-3829718873/5000000000) pt228.2 hd20.1 (by norm_num)) (imul_nx (-12846499/2000000000) (12846499/2000000000) pt228.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6351764969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595205251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-165575361/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1278320443/10000000000) := imul_px (-165575361/1250000000) (-1278320443/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1572799341/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1528568231/10000000000) := imul_px (-1572799341/10000000000) (-1528568231/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2614946709/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-904033743/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2023887869/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (722571751/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp232 rp233 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1085505446905370519/25600000000000000) := imul_nn (8679933469946793331/204800000000000000) (1085505446905370519/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (613845/131072) (616491/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2403/512) (1323/131072) (by norm_num) hx21
  have hc21r : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89356259/10000000000) := cos_encl2 _ (2403/512) (isub (-18200199/625000000) (-89356259/10000000000) (imul_py (-190284569/10000000000) (-95137437/5000000000) pt231.1 hd21.1 (by norm_num)) (imul_nx (-20183723/2000000000) (20183723/2000000000) pt231.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999575943/1000000000) := sin_encl2 _ (2403/512) (iadd (-100001101/100000000) (-999575943/1000000000) (imul_py (-4999094713/5000000000) (-1249710013/1250000000) pt231.2 hd21.1 (by norm_num)) (imul_nx (-960337/5000000000) (960337/5000000000) pt231.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-89356259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-999575943/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-28889329/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-2189983/1250000000) := imul_px (-28889329/5000000000) (-2189983/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-992078677/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-979922139/5000000000) := imul_px (-992078677/5000000000) (-979922139/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2672725367/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-36511747/200000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (7946103/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (465221363/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (848612869/10000000000) (78302501/625000000) hM hS21 (by norm_num)
  have e2 := imul_nn (34567779/625000000) (12958731981/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-606675909/5000000000) (-45989643/1250000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (37669103/2000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (13843654853/10000000000) := iadd (37669103/2000000000) (13843654853/10000000000) (iadd (1401697333/10000000000) (14211571997/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-37224356449/10000000000) (-3176727011/1250000000) hT hS21 (by norm_num)
  have f2 := imul_py (-109036257/2500000000) (-18468481/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-20833652217/5000000000) (-20578364919/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (395084187/1000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (8344816687/5000000000) := isub (395084187/1000000000) (8344816687/5000000000) (isub (-1162683999/312500000) (-1248883553/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (8143999/10000000000) (13541873/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-6908583043/2500000000) (-27282793147/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-27626188173/10000000000) (-27255709401/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-50294481/625000000) (-243892247/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (911021363/10000000000) (5812961/62500000) hM hi21 (by norm_num)
  have hYI := isub (-108424091/625000000) (-115491361/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1942258387209/10000000000) (-485095903873/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8700561523/10000000000) (2448191643/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (679905141/2000000000) (11222108311/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1943038981/10000000000) (-1705174571/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (364121681/2500000000) (475846687/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-14145323/2500000000) (-3048653/2000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (190142486297/5000000000) (77074925247/2000000000) hw hi21 (by norm_num)
  have hZI := isub (-385431207527/10000000000) (-380300215859/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3455494981/2500000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (27694514551/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (749702439/2500000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (8023949131/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3455494981/2500000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (749702439/2500000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (17/32) (137/256) (57047/4096) (3328827/16777216) (3455494981/2500000000) (749702439/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp234 rp235 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt174.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt174.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt174.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt174.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1345654769/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6702473349/10000000000) := imul_px (-1345654769/2000000000) (-6702473349/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-783342229/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1529543793/10000000000) := imul_px (-783342229/5000000000) (-1529543793/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (654345231/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3297526651/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-783342229/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1529543793/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp236 rp237 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt177.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt177.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt177.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt177.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-25505481/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5063056551/10000000000) := imul_px (-25505481/50000000) (-5063056551/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (437870103/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2236055239/10000000000) := imul_nn (437870103/2000000000) (2236055239/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-365874009/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-17655299/100000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (622666057/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (353255723/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp238 rp239 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt180.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt180.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt180.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt180.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2123810361/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2145192943/5000000000) := imul_nn (2123810361/5000000000) (2145192943/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (205551603/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2107009867/10000000000) := imul_nn (205551603/1000000000) (2107009867/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2418250677/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1262427993/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2678182087/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2813521313/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp240 rp241 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt183.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt183.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt183.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt183.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3869791457/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1913631649/5000000000) := imul_px (-3869791457/10000000000) (-1913631649/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-347958709/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1687953047/10000000000) := imul_px (-347958709/2000000000) (-1687953047/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-72577039/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-81400457/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (469194271/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (562784133/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp242 rp243 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt186.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt186.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt186.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt186.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1868970037/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (377274039/1000000000) := imul_nn (1868970037/5000000000) (377274039/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-72434801/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-674079531/10000000000) := imul_px (-72434801/1000000000) (-674079531/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1143199647/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1235166539/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (53510133/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (90297747/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp244 rp245 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt189.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt189.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt189.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt189.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-273686041/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-20560971/156250000) := imul_px (-273686041/2000000000) (-20560971/156250000) hp7 hc7 (by norm_num)
  have hi7 : (1614518747/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1635639879/5000000000) := imul_nn (1614518747/5000000000) (1635639879/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (917969089/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (577215467/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1721539013/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3722768493/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp246 rp247 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt192.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt192.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt192.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt192.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-128459363/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-630023059/2500000000) := imul_px (-128459363/500000000) (-630023059/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-521117539/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2032637643/10000000000) := imul_px (-521117539/2500000000) (-2032637643/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1651218171/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-682830651/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (135860787/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (33802617/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp248 rp249 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt195.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt195.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt195.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt195.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2067740437/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2118681949/10000000000) := imul_nn (2067740437/10000000000) (2118681949/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-4441483/19531250) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1112018471/5000000000) := imul_px (-4441483/19531250) (-1112018471/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (208261133/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (753020647/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-457715713/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-133476523/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp250 rp251 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt198.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt198.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt198.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt198.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2295085783/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2343279117/10000000000) := imul_nn (2295085783/10000000000) (2343279117/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (860361969/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (177268561/1000000000) := imul_nn (860361969/5000000000) (177268561/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2711608049/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (774074941/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (25165391/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (619389759/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp252 rp253 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt201.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt201.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt201.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt201.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-552294901/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1053386197/10000000000) := imul_px (-552294901/5000000000) (-1053386197/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1259013991/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (319917883/1250000000) := imul_nn (1259013991/5000000000) (319917883/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1607018247/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2042913567/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1661660247/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1899061291/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp254 rp255 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt204.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt204.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt204.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt204.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1321888101/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2616259887/10000000000) := imul_px (-1321888101/5000000000) (-2616259887/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-67883183/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-22662551/2500000000) := imul_px (-67883183/5000000000) (-22662551/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-207351591/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-7166829/125000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (199222133/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1853736189/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp256 rp257 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt207.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt207.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt207.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt207.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1038348803/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-123578551/1250000000) := imul_px (-1038348803/10000000000) (-123578551/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-582352561/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2288839581/10000000000) := imul_px (-582352561/2500000000) (-2288839581/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1037553379/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-195246841/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (214535971/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1418632797/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp258 rp259 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt210.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt210.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt210.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt210.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (690273589/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (715187137/5000000000) := imul_nn (690273589/5000000000) (715187137/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-99847989/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-60981597/312500000) := imul_px (-99847989/500000000) (-60981597/312500000) hp14 hs14 (by norm_num)
  have hS14 : (-34727979/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-65800227/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-142351987/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-532778307/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp260 rp261 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt213.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt213.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt213.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt213.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1161230341/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2347604461/10000000000) := imul_nn (1161230341/5000000000) (2347604461/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1465139/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (20259957/5000000000) := imul_px (-1465139/10000000000) (20259957/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (813950551/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2216004007/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-228056207/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-492258393/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp262 rp263 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt216.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt216.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt216.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt216.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (273208093/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (707205977/5000000000) := imul_nn (273208093/2000000000) (707205977/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1753640941/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (899491611/5000000000) := imul_nn (1753640941/10000000000) (899491611/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2993941567/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3630415961/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (306679953/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1306724829/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp264 rp265 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt219.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt219.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt219.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt219.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-413890761/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-184427723/5000000000) := imul_px (-413890761/10000000000) (-184427723/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2132324217/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1081803437/5000000000) := imul_nn (2132324217/10000000000) (1081803437/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1290025403/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (652312103/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2745684123/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3470331703/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp266 rp267 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt222.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt222.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt222.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt222.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-355041253/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-43310923/250000000) := imul_px (-355041253/2000000000) (-43310923/250000000) hp18 hc18 (by norm_num)
  have hi18 : (1162712859/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (241999101/2000000000) := imul_nn (1162712859/10000000000) (241999101/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (804844541/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (305824719/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1954198491/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (585040901/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp268 rp269 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt225.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt225.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt225.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt225.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-31967097/156250000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2016125257/10000000000) := imul_px (-31967097/156250000) (-2016125257/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-69159367/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-302501611/10000000000) := imul_px (-69159367/2000000000) (-302501611/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1241049667/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-243500831/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3562600147/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4377825597/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp270 rp271 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170897539009485638689/4096000000000000000) := imul_nn (8540832711899742699/204800000000000000) (170897539009485638689/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4219629/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8221/2048) (10477/1048576) (by norm_num) hx20
  have hc20r : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6351764969/10000000000) := cos_encl2 _ (8221/2048) (isub (-1301030857/2000000000) (-6351764969/10000000000) (imul_py (-257144803/400000000) (-6428299179/10000000000) pt228.1 hd20.1 (by norm_num)) (imul_nx (-7653421/1000000000) (7653421/1000000000) pt228.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595205251/10000000000) := sin_encl2 _ (8221/2048) (iadd (-3862026297/5000000000) (-7595205251/10000000000) (imul_py (-7659820099/10000000000) (-3829718873/5000000000) pt228.2 hd20.1 (by norm_num)) (imul_nx (-12846499/2000000000) (12846499/2000000000) pt228.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6351764969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595205251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-327298163/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-252689773/2000000000) := imul_px (-327298163/2500000000) (-252689773/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-194312703/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1510785349/10000000000) := imul_px (-194312703/1250000000) (-1510785349/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2550242319/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1750450527/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2008098523/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (358380031/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp272 rp273 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1085505446905370519/25600000000000000) := imul_nn (8679933469946793331/204800000000000000) (1085505446905370519/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (613845/131072) (616491/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2403/512) (1323/131072) (by norm_num) hx21
  have hc21r : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89356259/10000000000) := cos_encl2 _ (2403/512) (isub (-18200199/625000000) (-89356259/10000000000) (imul_py (-190284569/10000000000) (-95137437/5000000000) pt231.1 hd21.1 (by norm_num)) (imul_nx (-20183723/2000000000) (20183723/2000000000) pt231.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999575943/1000000000) := sin_encl2 _ (2403/512) (iadd (-100001101/100000000) (-999575943/1000000000) (imul_py (-4999094713/5000000000) (-1249710013/1250000000) pt231.2 hd21.1 (by norm_num)) (imul_nx (-960337/5000000000) (960337/5000000000) pt231.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-89356259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-999575943/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-14273897/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-865637/500000000) := imul_px (-14273897/2500000000) (-865637/500000000) hp21 hc21 (by norm_num)
  have hi21 : (-490175071/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1936674457/10000000000) := imul_px (-490175071/2500000000) (-1936674457/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2607337907/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1767763267/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (47398239/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (930365791/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (40741419/500000000) (1212004731/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (659826071/10000000000) (12957660469/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-299751837/2500000000) (-18178377/500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (275647103/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (690304883/500000000) := iadd (275647103/10000000000) (690304883/500000000) (iadd (1474654451/10000000000) (35424163/25000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-18156836619/5000000000) (-24608852901/10000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-108118681/2500000000) (-174781/80000000) hM hI21 (by norm_num)
  have f3 := icmul (-10293676491/2500000000) (-40670163597/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (68411531/156250000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (16998327787/10000000000) := isub (68411531/156250000) (16998327787/10000000000) (isub (-36291825613/10000000000) (-24176378177/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (7980091/10000000000) (1658783/625000000) hM hr21 (by norm_num)
  have u2 := imul_px (-13653817029/5000000000) (-13480124211/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-27299653967/10000000000) (-13466853947/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-159039649/2000000000) (-48201779/2000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (446342941/5000000000) (911419273/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-853308759/5000000000) (-1133694777/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1942255640627/10000000000) (-194038086891/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9788131713/10000000000) (5440425873/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (839832737/2500000000) (2217884557/2000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-2133408911/10000000000) (-1895642467/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (1225922037/10000000000) (4596890159/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-62124863/10000000000) (-16945937/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (187894303283/5000000000) (190409059309/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-380880243481/10000000000) (-375805552503/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13747365819/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (274924079/100000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1716877917/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (16360344671/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13747365819/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1716877917/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (137/256) (69/128) (57047/4096) (3289473/16777216) (13747365819/10000000000) (1716877917/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

end RB2_H_c42
end EM

#print axioms EM.RB2_H_c42.tile0
#print axioms EM.RB2_H_c42.tile1
#print axioms EM.RB2_H_c42.tile2
#print axioms EM.RB2_H_c42.tile3
#print axioms EM.RB2_H_c42.tile4
#print axioms EM.RB2_H_c42.tile5
#print axioms EM.RB2_H_c42.tile6
#print axioms EM.RB2_H_c42.tile7
#print axioms EM.RB2_H_c42.tile8
#print axioms EM.RB2_H_c42.tile9
