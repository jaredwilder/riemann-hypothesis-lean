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
namespace RB2_H_c44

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

theorem pt0 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 140 256 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2878791/4194304) :=
  rpow_hi 2 (by norm_num) (139/256) 139 256 (2878791/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9226162379/10000000000) ≤ Real.cos (5623/2048) ∧ Real.cos (5623/2048) ≤ (-4613081189/5000000000)) ∧ ((3857191693/10000000000) ≤ Real.sin (5623/2048) ∧ Real.sin (5623/2048) ≤ (1928595847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 140 256 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (9239705/16777216) :=
  rpow_hi 3 (by norm_num) (139/256) 139 256 (9239705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4454031617/5000000000) ≤ Real.cos (483/1024) ∧ Real.cos (483/1024) ≤ (1781612647/2000000000)) ∧ ((4543832019/10000000000) ≤ Real.sin (483/1024) ∧ Real.sin (483/1024) ≤ (227191601/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 140 256 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7903515/16777216) :=
  rpow_hi 4 (by norm_num) (139/256) 139 256 (7903515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 140 256 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7001663/16777216) :=
  rpow_hi 5 (by norm_num) (139/256) 139 256 (7001663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9872052191/10000000000) ≤ Real.cos (3135/512) ∧ Real.cos (3135/512) ≤ (308501631/312500000)) ∧ ((-398637173/2500000000) ≤ Real.sin (3135/512) ∧ Real.sin (3135/512) ≤ (-1594548691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 140 256 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (6341737/16777216) :=
  rpow_hi 6 (by norm_num) (139/256) 139 256 (6341737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4054626771/10000000000) ≤ Real.cos (509/256) ∧ Real.cos (509/256) ≤ (-405462677/1000000000)) ∧ ((9141116001/10000000000) ≤ Real.sin (509/256) ∧ Real.sin (509/256) ≤ (4570558001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 140 256 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (5832547/16777216) :=
  rpow_hi 7 (by norm_num) (139/256) 139 256 (5832547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7599706043/10000000000) ≤ Real.cos (7883/2048) ∧ Real.cos (7883/2048) ≤ (-3799853021/5000000000)) ∧ ((-6499574453/10000000000) ≤ Real.sin (7883/2048) ∧ Real.sin (7883/2048) ≤ (-1624893613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 140 256 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2712317/8388608) :=
  rpow_hi 8 (by norm_num) (139/256) 139 256 (2712317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7020938309/10000000000) ≤ Real.cos (11245/2048) ∧ Real.cos (11245/2048) ≤ (702093831/1000000000)) ∧ ((-356042221/500000000) ≤ Real.sin (11245/2048) ∧ Real.sin (11245/2048) ≤ (-7120844419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 140 256 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (79509/262144) :=
  rpow_hi 9 (by norm_num) (139/256) 139 256 (79509/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1559825991/2000000000) ≤ Real.cos (1385/2048) ∧ Real.cos (1385/2048) ≤ (1949782489/2500000000)) ∧ ((6258879447/10000000000) ≤ Real.sin (1385/2048) ∧ Real.sin (1385/2048) ≤ (782359931/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 140 256 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2402821/8388608) :=
  rpow_hi 10 (by norm_num) (139/256) 139 256 (2402821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2100693707/5000000000) ≤ Real.cos (4105/2048) ∧ Real.cos (4105/2048) ≤ (-4201387413/10000000000)) ∧ ((9074598823/10000000000) ≤ Real.sin (4105/2048) ∧ Real.sin (4105/2048) ≤ (1134324853/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 140 256 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4563273/16777216) :=
  rpow_hi 11 (by norm_num) (139/256) 139 256 (4563273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-99713669/100000000) ≤ Real.cos (6589/2048) ∧ Real.cos (6589/2048) ≤ (-9971366899/10000000000)) ∧ ((-189050613/2500000000) ≤ Real.sin (6589/2048) ∧ Real.sin (6589/2048) ≤ (-756202451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 140 256 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4352697/16777216) :=
  rpow_hi 12 (by norm_num) (139/256) 139 256 (4352697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3707992283/10000000000) ≤ Real.cos (8873/2048) ∧ Real.cos (8873/2048) ≤ (-1853996141/5000000000)) ∧ ((-9287130517/10000000000) ≤ Real.sin (8873/2048) ∧ Real.sin (8873/2048) ≤ (-2321782629/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 140 256 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2083789/8388608) :=
  rpow_hi 13 (by norm_num) (139/256) 139 256 (2083789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6078369233/10000000000) ≤ Real.cos (10989/2048) ∧ Real.cos (10989/2048) ≤ (3039184617/5000000000)) ∧ ((-3970309417/5000000000) ≤ Real.sin (10989/2048) ∧ Real.sin (10989/2048) ≤ (-7940618833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 140 256 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4003211/16777216) :=
  rpow_hi 14 (by norm_num) (139/256) 139 256 (4003211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9990345601/10000000000) ≤ Real.cos (45/1024) ∧ Real.cos (45/1024) ≤ (4995172801/5000000000)) ∧ ((219655847/5000000000) ≤ Real.sin (45/1024) ∧ Real.sin (45/1024) ≤ (87862339/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 140 256 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3856021/16777216) :=
  rpow_hi 15 (by norm_num) (139/256) 139 256 (3856021/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1467679529/2500000000) ≤ Real.cos (483/512) ∧ Real.cos (483/512) ≤ (5870718117/10000000000)) ∧ ((809534859/1000000000) ≤ Real.sin (483/512) ∧ Real.sin (483/512) ≤ (8095348591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 140 256 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3723237/16777216) :=
  rpow_hi 16 (by norm_num) (139/256) 139 256 (3723237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1080302683/5000000000) ≤ Real.cos (3663/2048) ∧ Real.cos (3663/2048) ≤ (-432121073/2000000000)) ∧ ((9763799693/10000000000) ≤ Real.sin (3663/2048) ∧ Real.sin (3663/2048) ≤ (4881899847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 140 256 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3602673/16777216) :=
  rpow_hi 17 (by norm_num) (139/256) 139 256 (3602673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4245197437/5000000000) ≤ Real.cos (2647/1024) ∧ Real.cos (2647/1024) ≤ (-8490394873/10000000000)) ∧ ((5283293943/10000000000) ≤ Real.sin (2647/1024) ∧ Real.sin (2647/1024) ≤ (660411743/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 140 256 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3492581/16777216) :=
  rpow_hi 18 (by norm_num) (139/256) 139 256 (3492581/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9806044037/10000000000) ≤ Real.cos (3419/1024) ∧ Real.cos (3419/1024) ≤ (-2451511009/2500000000)) ∧ ((-1959974581/10000000000) ≤ Real.sin (3419/1024) ∧ Real.sin (3419/1024) ≤ (-97998729/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 140 256 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (847885/4194304) :=
  rpow_hi 19 (by norm_num) (139/256) 139 256 (847885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (35/64) 140 256 (3260009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3298387/16777216) :=
  rpow_hi 20 (by norm_num) (139/256) 139 256 (3298387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((42015823/2000000000) ≤ Real.cos (4847/1024) ∧ Real.cos (4847/1024) ≤ (52519779/2500000000)) ∧ ((-1999558619/2000000000) ≤ Real.sin (4847/1024) ∧ Real.sin (4847/1024) ≤ (-4998896547/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (35/64) 140 256 (3174175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3212155/16777216) :=
  rpow_hi 21 (by norm_num) (139/256) 139 256 (3212155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((124110481/200000000) ≤ Real.cos (5511/1024) ∧ Real.cos (5511/1024) ≤ (6205524051/10000000000)) ∧ ((-7841649779/10000000000) ≤ Real.sin (5511/1024) ∧ Real.sin (5511/1024) ≤ (-3920824889/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (35/64) 140 256 (3094441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (783009/4194304) :=
  rpow_hi 22 (by norm_num) (139/256) 139 256 (783009/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9605785563/10000000000) ≤ Real.cos (12291/2048) ∧ Real.cos (12291/2048) ≤ (2401446391/2500000000)) ∧ ((-556017399/2000000000) ≤ Real.sin (12291/2048) ∧ Real.sin (12291/2048) ≤ (-1390043497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (35/64) 140 256 (3020123/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (1528673/8388608) :=
  rpow_hi 23 (by norm_num) (139/256) 139 256 (1528673/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9712801169/10000000000) ≤ Real.cos (3463/1024) ∧ Real.cos (3463/1024) ≤ (-607050073/625000000)) ∧ ((-2379389303/10000000000) ≤ Real.sin (3463/1024) ∧ Real.sin (3463/1024) ≤ (-1189694651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (139/256) 139 256 (11515159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 138 256 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-9252314127/10000000000) ≤ Real.cos (5637/2048) ∧ Real.cos (5637/2048) ≤ (-4626157063/5000000000)) ∧ ((237127037/625000000) ≤ Real.sin (5637/2048) ∧ Real.sin (5637/2048) ≤ (3794032593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (139/256) 139 256 (2309925/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 138 256 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((1773105159/2000000000) ≤ Real.cos (985/2048) ∧ Real.cos (985/2048) ≤ (2216381449/2500000000)) ∧ ((4626278457/10000000000) ≤ Real.sin (985/2048) ∧ Real.sin (985/2048) ≤ (2313139229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (139/256) 139 256 (3951755/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 138 256 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9001456717/10000000000) ≤ Real.cos (7357/2048) ∧ Real.cos (7357/2048) ≤ (-2250364179/2500000000)) ∧ ((-2177944959/5000000000) ≤ Real.sin (7357/2048) ∧ Real.sin (7357/2048) ≤ (-4355889917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (139/256) 139 256 (3500829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 138 256 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((9890060029/10000000000) ≤ Real.cos (3141/512) ∧ Real.cos (3141/512) ≤ (989006003/1000000000)) ∧ ((-73937687/500000000) ≤ Real.sin (3141/512) ∧ Real.sin (3141/512) ≤ (-1478753739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (139/256) 139 256 (1585433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 138 256 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-2085173119/5000000000) ≤ Real.cos (2049/1024) ∧ Real.cos (2049/1024) ≤ (-4170346237/10000000000)) ∧ ((9088905999/10000000000) ≤ Real.sin (2049/1024) ∧ Real.sin (2049/1024) ≤ (4544453/5000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (139/256) 139 256 (2916271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 138 256 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-234691787/312500000) ≤ Real.cos (7911/2048) ∧ Real.cos (7911/2048) ≤ (-7510137183/10000000000)) ∧ ((-3301433003/5000000000) ≤ Real.sin (7911/2048) ∧ Real.sin (7911/2048) ≤ (-1320573201/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (139/256) 139 256 (5424629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 138 256 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((1781122643/2500000000) ≤ Real.cos (11275/2048) ∧ Real.cos (11275/2048) ≤ (7124490573/10000000000)) ∧ ((-438577397/625000000) ≤ Real.sin (11275/2048) ∧ Real.sin (11275/2048) ≤ (-7017238351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (139/256) 139 256 (5088571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 138 256 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((3851750611/5000000000) ≤ Real.cos (177/256) ∧ Real.cos (177/256) ≤ (7703501223/10000000000)) ∧ ((6376211171/10000000000) ≤ Real.sin (177/256) ∧ Real.sin (177/256) ≤ (1594052793/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (139/256) 139 256 (4805637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 138 256 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (139/256) 139 256 (1140817/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 138 256 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-9957888081/10000000000) ≤ Real.cos (3311/1024) ∧ Real.cos (3311/1024) ≤ (-124473601/125000000)) ∧ ((-229192193/2500000000) ≤ Real.sin (3311/1024) ∧ Real.sin (3311/1024) ≤ (-916768771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (139/256) 139 256 (1088173/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 138 256 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-354874293/1000000000) ≤ Real.cos (2227/512) ∧ Real.cos (2227/512) ≤ (-3548742929/10000000000)) ∧ ((-4674570131/5000000000) ≤ Real.sin (2227/512) ∧ Real.sin (2227/512) ≤ (-9349140261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (139/256) 139 256 (4167573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 138 256 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((6213178951/10000000000) ≤ Real.cos (689/128) ∧ Real.cos (689/128) ≤ (776647369/1250000000)) ∧ ((-7835585959/10000000000) ≤ Real.sin (689/128) ∧ Real.sin (689/128) ≤ (-3917792979/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (139/256) 139 256 (2001603/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 138 256 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((4990389447/5000000000) ≤ Real.cos (127/2048) ∧ Real.cos (127/2048) ≤ (1996155779/2000000000)) ∧ ((24788793/400000000) ≤ Real.sin (127/2048) ∧ Real.sin (127/2048) ≤ (309859913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (139/256) 139 256 (241001/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 138 256 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((228780381/400000000) ≤ Real.cos (985/1024) ∧ Real.cos (985/1024) ≤ (2859754763/5000000000)) ∧ ((8202878201/10000000000) ≤ Real.sin (985/1024) ∧ Real.sin (985/1024) ≤ (4101439101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (139/256) 139 256 (116351/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 138 256 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-2341387311/10000000000) ≤ Real.cos (3701/2048) ∧ Real.cos (3701/2048) ≤ (-234138731/1000000000)) ∧ ((9722031961/10000000000) ≤ Real.sin (3701/2048) ∧ Real.sin (3701/2048) ≤ (4861015981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (139/256) 139 256 (900667/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 138 256 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (139/256) 139 256 (109143/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 138 256 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-4883472303/5000000000) ≤ Real.cos (6877/2048) ∧ Real.cos (6877/2048) ≤ (-1953388921/2000000000)) ∧ ((-1073172059/5000000000) ≤ Real.sin (6877/2048) ∧ Real.sin (6877/2048) ≤ (-2146344117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (139/256) 139 256 (3391535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 138 256 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-5965108703/10000000000) ≤ Real.cos (4171/1024) ∧ Real.cos (4171/1024) ≤ (-2982554351/5000000000)) ∧ ((-8026049973/10000000000) ≤ Real.sin (4171/1024) ∧ Real.sin (4171/1024) ≤ (-2006512493/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (139/256) 139 256 (1649191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 138 256 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((410174781/10000000000) ≤ Real.cos (9735/2048) ∧ Real.cos (9735/2048) ≤ (205087391/5000000000)) ∧ ((-2497896073/2500000000) ≤ Real.sin (9735/2048) ∧ Real.sin (9735/2048) ≤ (-9991584291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (139/256) 139 256 (1606075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((21:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (406323/2097152) :=
  rpow_hi 21 (by norm_num) (69/128) 138 256 (406323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((3182511489/5000000000) ≤ Real.cos (1383/256) ∧ Real.cos (1383/256) ≤ (6365022979/10000000000)) ∧ ((-7712748051/10000000000) ≤ Real.sin (1383/256) ∧ Real.sin (1383/256) ≤ (-154254961/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (139/256) 139 256 (3132031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((22:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1585041/8388608) :=
  rpow_hi 22 (by norm_num) (69/128) 138 256 (1585041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((4830387593/5000000000) ≤ Real.cos (12333/2048) ∧ Real.cos (12333/2048) ≤ (9660775187/10000000000)) ∧ ((-2582522563/10000000000) ≤ Real.sin (12333/2048) ∧ Real.sin (12333/2048) ≤ (-1291261281/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (139/256) 139 256 (3057341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((23:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3095023/16777216) :=
  rpow_hi 23 (by norm_num) (69/128) 138 256 (3095023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((9452229051/10000000000) ≤ Real.cos (681/2048) ∧ Real.cos (681/2048) ≤ (2363057263/2500000000)) ∧ ((1632127903/5000000000) ≤ Real.sin (681/2048) ∧ Real.sin (681/2048) ≤ (3264255807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (139/256) 139 256 (746875/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((24:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (378103/2097152) :=
  rpow_hi 24 (by norm_num) (69/128) 138 256 (378103/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((1550388651/2500000000) ≤ Real.cos (1847/2048) ∧ Real.cos (1847/2048) ≤ (1240310921/2000000000)) ∧ ((980598673/1250000000) ≤ Real.sin (1847/2048) ∧ Real.sin (1847/2048) ≤ (1568957877/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (139/256) 139 256 (2922011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((25:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (739747/4194304) :=
  rpow_hi 25 (by norm_num) (69/128) 138 256 (739747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (35/64) 140 256 (1475321/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((24:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2987505/16777216) :=
  rpow_hi 24 (by norm_num) (139/256) 139 256 (2987505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-2436105781/2500000000) ≤ Real.cos (3449/1024) ∧ Real.cos (3449/1024) ≤ (-9744423123/10000000000)) ∧ ((-1123189431/5000000000) ≤ Real.sin (3449/1024) ∧ Real.sin (3449/1024) ≤ (-2246378861/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-4584336363/5000000000) ≤ Real.cos (5593/2048) ∧ Real.cos (5593/2048) ≤ (-366746909/400000000)) ∧ ((3991921899/10000000000) ≤ Real.sin (5593/2048) ∧ Real.sin (5593/2048) ≤ (39919219/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((8988695749/10000000000) ≤ Real.cos (929/2048) ∧ Real.cos (929/2048) ≤ (35954783/40000000)) ∧ ((2191081281/5000000000) ≤ Real.sin (929/2048) ∧ Real.sin (929/2048) ≤ (4382162563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-9135148681/10000000000) ≤ Real.cos (1823/512) ∧ Real.cos (1823/512) ≤ (-228378717/250000000)) ∧ ((-2034026707/5000000000) ≤ Real.sin (1823/512) ∧ Real.sin (1823/512) ≤ (-4068053413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((9831079549/10000000000) ≤ Real.cos (12491/2048) ∧ Real.cos (12491/2048) ≤ (196621591/200000000)) ∧ ((-915133173/5000000000) ≤ Real.sin (12491/2048) ∧ Real.sin (12491/2048) ≤ (-366053269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((-3816733439/10000000000) ≤ Real.cos (4019/2048) ∧ Real.cos (4019/2048) ≤ (-1908366719/5000000000)) ∧ ((4621486391/5000000000) ≤ Real.sin (4019/2048) ∧ Real.sin (4019/2048) ≤ (9242972783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-7774565737/10000000000) ≤ Real.cos (7827/2048) ∧ Real.cos (7827/2048) ≤ (-971820717/1250000000)) ∧ ((-3144683117/5000000000) ≤ Real.sin (7827/2048) ∧ Real.sin (7827/2048) ≤ (-6289366233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((681291191/1000000000) ≤ Real.cos (5593/1024) ∧ Real.cos (5593/1024) ≤ (6812911911/10000000000)) ∧ ((-228753909/312500000) ≤ Real.sin (5593/1024) ∧ Real.sin (5593/1024) ≤ (-7320125087/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((3993971839/5000000000) ≤ Real.cos (661/1024) ∧ Real.cos (661/1024) ≤ (7987943679/10000000000)) ∧ ((3008020769/5000000000) ≤ Real.sin (661/1024) ∧ Real.sin (661/1024) ≤ (6016041539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-782261541/2000000000) ≤ Real.cos (505/256) ∧ Real.cos (505/256) ≤ (-488913463/1250000000)) ∧ ((920335113/1000000000) ≤ Real.sin (505/256) ∧ Real.sin (505/256) ≤ (9203351131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-2009362643/5000000000) ≤ Real.cos (2201/512) ∧ Real.cos (2201/512) ≤ (-803745057/2000000000)) ∧ ((-9156956213/10000000000) ≤ Real.sin (2201/512) ∧ Real.sin (2201/512) ≤ (-2289239053/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((2899743457/5000000000) ≤ Real.cos (5459/1024) ∧ Real.cos (5459/1024) ≤ (1159897383/2000000000)) ∧ ((-8146530031/10000000000) ≤ Real.sin (5459/1024) ∧ Real.sin (5459/1024) ≤ (-814653003/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((4999827003/5000000000) ≤ Real.cos (12885/2048) ∧ Real.cos (12885/2048) ≤ (9999654007/10000000000)) ∧ ((83185031/10000000000) ≤ Real.sin (12885/2048) ∧ Real.sin (12885/2048) ≤ (10398129/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((6163176193/10000000000) ≤ Real.cos (1857/2048) ∧ Real.cos (1857/2048) ≤ (3081588097/5000000000)) ∧ ((314999071/400000000) ≤ Real.sin (1857/2048) ∧ Real.sin (1857/2048) ≤ (984372097/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((-1792068943/10000000000) ≤ Real.cos (1793/1024) ∧ Real.cos (1793/1024) ≤ (-896034471/5000000000)) ∧ ((2459528523/2500000000) ≤ Real.sin (1793/1024) ∧ Real.sin (1793/1024) ≤ (9838114093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((-1656613447/2000000000) ≤ Real.cos (163/64) ∧ Real.cos (163/64) ≤ (-4141533617/5000000000)) ∧ ((2801374537/5000000000) ≤ Real.sin (163/64) ∧ Real.sin (163/64) ≤ (224109963/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 71 128 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 70 128 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((-1234388201/1250000000) ≤ Real.cos (3379/1024) ∧ Real.cos (3379/1024) ≤ (-9875105607/10000000000)) ∧ ((-19694103/125000000) ≤ Real.sin (3379/1024) ∧ Real.sin (3379/1024) ≤ (-1575528239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 71 128 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 70 128 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((-257144803/400000000) ≤ Real.cos (8221/2048) ∧ Real.cos (8221/2048) ≤ (-3214310037/5000000000)) ∧ ((-7659820099/10000000000) ≤ Real.sin (8221/2048) ∧ Real.sin (8221/2048) ≤ (-3829910049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 71 128 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 70 128 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((-190284569/10000000000) ≤ Real.cos (2403/512) ∧ Real.cos (2403/512) ≤ (-23785571/1250000000)) ∧ ((-4999094713/5000000000) ≤ Real.sin (2403/512) ∧ Real.sin (2403/512) ≤ (-399927577/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (71/128) 71 128 (3099567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((21:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (793545/4194304) :=
  rpow_hi 21 (by norm_num) (35/64) 70 128 (793545/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((5882714321/10000000000) ≤ Real.cos (10939/2048) ∧ Real.cos (10939/2048) ≤ (2941357161/5000000000)) ∧ ((-505414713/625000000) ≤ Real.sin (10939/2048) ∧ Real.sin (10939/2048) ≤ (-8086635407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (71/128) 71 128 (3020609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((22:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1547223/8388608) :=
  rpow_hi 22 (by norm_num) (35/64) 70 128 (1547223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((1896432413/2000000000) ≤ Real.cos (6103/1024) ∧ Real.cos (6103/1024) ≤ (4741081033/5000000000)) ∧ ((-3176256061/10000000000) ≤ Real.sin (6103/1024) ∧ Real.sin (6103/1024) ≤ (-158812803/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (71/128) 71 128 (2947041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((23:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (94379/524288) :=
  rpow_hi 23 (by norm_num) (35/64) 70 128 (94379/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((75304361/78125000) ≤ Real.cos (69/256) ∧ Real.cos (69/256) ≤ (9638958209/10000000000)) ∧ ((2662796397/10000000000) ≤ Real.sin (69/256) ∧ Real.sin (69/256) ≤ (1331398199/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (71/128) 71 128 (719571/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((24:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2950647/16777216) :=
  rpow_hi 24 (by norm_num) (35/64) 70 128 (2950647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((6690320713/10000000000) ≤ Real.cos (429/512) ∧ Real.cos (429/512) ≤ (3345160357/5000000000)) ∧ ((7432335349/10000000000) ≤ Real.sin (429/512) ∧ Real.sin (429/512) ≤ (148646707/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (71/128) 71 128 (1406921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((25:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2885505/16777216) :=
  rpow_hi 25 (by norm_num) (35/64) 70 128 (2885505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((927196921/5000000000) ≤ Real.cos (2835/2048) ∧ Real.cos (2835/2048) ≤ (1854393843/10000000000)) ∧ ((9826557051/10000000000) ≤ Real.sin (2835/2048) ∧ Real.sin (2835/2048) ≤ (2456639263/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (71/128) 71 128 (2753287/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((26:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2824273/16777216) :=
  rpow_hi 26 (by norm_num) (35/64) 70 128 (2824273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt215 : ((-3324231153/10000000000) ≤ Real.cos (3911/2048) ∧ Real.cos (3911/2048) ≤ (-207764447/625000000)) ∧ ((9431303581/10000000000) ≤ Real.sin (3911/2048) ∧ Real.sin (3911/2048) ≤ (4715651791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp216 : (337031/2097152) ≤ (((27:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (71/128) 71 128 (337031/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((27:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (691645/4194304) :=
  rpow_hi 27 (by norm_num) (35/64) 70 128 (691645/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt218 : ((-7481166493/10000000000) ≤ Real.cos (1237/512) ∧ Real.cos (1237/512) ≤ (-1870291623/2500000000)) ∧ ((3317836189/5000000000) ≤ Real.sin (1237/512) ∧ Real.sin (1237/512) ≤ (6635672379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (2642403/16777216) ≤ (((28:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (71/128) 71 128 (2642403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((28:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (678025/4194304) :=
  rpow_hi 28 (by norm_num) (35/64) 70 128 (678025/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((-9720918899/10000000000) ≤ Real.cos (5949/2048) ∧ Real.cos (5949/2048) ≤ (-4860459449/5000000000)) ∧ ((586501053/2500000000) ≤ Real.sin (5949/2048) ∧ Real.sin (5949/2048) ≤ (2346004213/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (1295733/8388608) ≤ (((29:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (71/128) 71 128 (1295733/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((29:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1330275/8388608) :=
  rpow_hi 29 (by norm_num) (35/64) 70 128 (1330275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((-4866669179/5000000000) ≤ Real.cos (1727/512) ∧ Real.cos (1727/512) ≤ (-9733338357/10000000000)) ∧ ((-458786417/2000000000) ≤ Real.sin (1727/512) ∧ Real.sin (1727/512) ≤ (-573483021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (141/256) 141 256 (5726485/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 140 256 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt227 : ((-2299416063/2500000000) ≤ Real.cos (701/256) ∧ Real.cos (701/256) ≤ (-9197664251/10000000000)) ∧ ((3924662063/10000000000) ≤ Real.sin (701/256) ∧ Real.sin (701/256) ≤ (245291379/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp228 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (141/256) 141 256 (9160735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 140 256 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt230 : ((8949833969/10000000000) ≤ Real.cos (947/2048) ∧ Real.cos (947/2048) ≤ (894983397/1000000000)) ∧ ((4460994499/10000000000) ≤ Real.sin (947/2048) ∧ Real.sin (947/2048) ≤ (8921989/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp231 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (141/256) 141 256 (7818373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 140 256 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt233 : ((-9090922661/10000000000) ≤ Real.cos (3657/1024) ∧ Real.cos (3657/1024) ≤ (-454546133/500000000)) ∧ ((-2082974147/5000000000) ≤ Real.sin (3657/1024) ∧ Real.sin (3657/1024) ≤ (-4165948293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp234 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (141/256) 141 256 (1728543/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 140 256 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt236 : ((9851852453/10000000000) ≤ Real.cos (12515/2048) ∧ Real.cos (12515/2048) ≤ (4925926227/5000000000)) ∧ ((-1714935347/10000000000) ≤ Real.sin (12515/2048) ∧ Real.sin (12515/2048) ≤ (-857467673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp237 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (141/256) 141 256 (3126789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 140 256 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt239 : ((-786753029/2000000000) ≤ Real.cos (4045/2048) ∧ Real.cos (4045/2048) ≤ (-491720643/1250000000)) ∧ ((9193774621/10000000000) ≤ Real.sin (4045/2048) ∧ Real.sin (4045/2048) ≤ (4596887311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp240 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (141/256) 141 256 (179517/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 140 256 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt242 : ((-3843927193/5000000000) ≤ Real.cos (7855/2048) ∧ Real.cos (7855/2048) ≤ (-1537570877/2000000000)) ∧ ((-3197534009/5000000000) ≤ Real.sin (7855/2048) ∧ Real.sin (7855/2048) ≤ (-6395068017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp243 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (141/256) 141 256 (5337215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 140 256 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt245 : ((6919405537/10000000000) ≤ Real.cos (701/128) ∧ Real.cos (701/128) ≤ (3459702769/5000000000)) ∧ ((-7219544793/10000000000) ≤ Real.sin (701/128) ∧ Real.sin (701/128) ≤ (-902443099/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp246 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (141/256) 141 256 (5001967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 140 256 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt248 : ((7892971783/10000000000) ≤ Real.cos (677/1024) ∧ Real.cos (677/1024) ≤ (986621473/1250000000)) ∧ ((3070056857/5000000000) ≤ Real.sin (677/1024) ∧ Real.sin (677/1024) ≤ (1228022743/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp249 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (141/256) 141 256 (4719961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 140 256 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt251 : ((-4059089723/10000000000) ≤ Real.cos (4073/2048) ∧ Real.cos (4073/2048) ≤ (-2029544861/5000000000)) ∧ ((9139135113/10000000000) ≤ Real.sin (4073/2048) ∧ Real.sin (4073/2048) ≤ (4569567557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp252 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (141/256) 141 256 (4478577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 140 256 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt254 : ((-623909149/625000000) ≤ Real.cos (6555/2048) ∧ Real.cos (6555/2048) ≤ (-9982546383/10000000000)) ∧ ((-590565579/10000000000) ≤ Real.sin (6555/2048) ∧ Real.sin (6555/2048) ≤ (-295282789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp255 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (141/256) 141 256 (4269007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 140 256 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt257 : ((-3861655107/10000000000) ≤ Real.cos (8839/2048) ∧ Real.cos (8839/2048) ≤ (-1930827553/5000000000)) ∧ ((-9224295087/10000000000) ≤ Real.sin (8839/2048) ∧ Real.sin (8839/2048) ≤ (-4612147543/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp258 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (141/256) 141 256 (4084891/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 140 256 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt260 : ((371116011/625000000) ≤ Real.cos (10953/2048) ∧ Real.cos (10953/2048) ≤ (5937856177/10000000000)) ∧ ((-804623291/1000000000) ≤ Real.sin (10953/2048) ∧ Real.sin (10953/2048) ≤ (-8046232909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp261 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (141/256) 141 256 (1960757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 140 256 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt263 : ((4998262029/5000000000) ≤ Real.cos (27/1024) ∧ Real.cos (27/1024) ≤ (9996524059/10000000000)) ∧ ((65910331/2500000000) ≤ Real.sin (27/1024) ∧ Real.sin (27/1024) ≤ (10545653/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp264 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (141/256) 141 256 (943823/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 140 256 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt266 : ((1504001489/2500000000) ≤ Real.cos (1895/2048) ∧ Real.cos (1895/2048) ≤ (6016005957/10000000000)) ∧ ((1996992619/2500000000) ≤ Real.sin (1895/2048) ∧ Real.sin (1895/2048) ≤ (7987970477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp267 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (141/256) 141 256 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 140 256 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt269 : ((-494769899/2500000000) ≤ Real.cos (3625/2048) ∧ Real.cos (3625/2048) ≤ (-395815919/2000000000)) ∧ ((392088243/400000000) ≤ Real.sin (3625/2048) ∧ Real.sin (3625/2048) ≤ (2450551519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp270 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (141/256) 141 256 (3523801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 140 256 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt272 : ((-1048531493/1250000000) ≤ Real.cos (5255/2048) ∧ Real.cos (5255/2048) ≤ (-8388251943/10000000000)) ∧ ((5444008571/10000000000) ≤ Real.sin (5255/2048) ∧ Real.sin (5255/2048) ≤ (1361002143/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp273 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (141/256) 141 256 (1707297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 140 256 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt275 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp276 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (141/256) 141 256 (3314409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 140 256 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt278 : ((-3138898801/5000000000) ≤ Real.cos (8261/2048) ∧ Real.cos (8261/2048) ≤ (-6277797601/10000000000)) ∧ ((-3891955077/5000000000) ≤ Real.sin (8261/2048) ∧ Real.sin (8261/2048) ≤ (-7783910153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp279 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (141/256) 141 256 (1611041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 140 256 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt281 : ((9899257/10000000000) ≤ Real.cos (9653/2048) ∧ Real.cos (9653/2048) ≤ (4949629/5000000000)) ∧ ((-9999995101/10000000000) ≤ Real.sin (9653/2048) ∧ Real.sin (9653/2048) ≤ (-99999951/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp282 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (141/256) 141 256 (3136649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((21:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (793545/4194304) :=
  rpow_hi 21 (by norm_num) (35/64) 140 256 (793545/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 142 256 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (((2:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (11452975/16777216) :=
  rpow_hi 2 (by norm_num) (141/256) 141 256 (11452975/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 142 256 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((3:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2290185/4194304) :=
  rpow_hi 3 (by norm_num) (141/256) 141 256 (2290185/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 142 256 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((4:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3909189/8388608) :=
  rpow_hi 4 (by norm_num) (141/256) 141 256 (3909189/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 142 256 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((5:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6914177/16777216) :=
  rpow_hi 5 (by norm_num) (141/256) 141 256 (6914177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 142 256 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((6:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6253583/16777216) :=
  rpow_hi 6 (by norm_num) (141/256) 141 256 (6253583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 142 256 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((7:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (5744549/16777216) :=
  rpow_hi 7 (by norm_num) (141/256) 141 256 (5744549/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 142 256 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((8:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1334305/4194304) :=
  rpow_hi 8 (by norm_num) (141/256) 141 256 (1334305/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 142 256 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((9:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1250493/4194304) :=
  rpow_hi 9 (by norm_num) (141/256) 141 256 (1250493/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 142 256 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((10:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2359983/8388608) :=
  rpow_hi 10 (by norm_num) (141/256) 141 256 (2359983/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 142 256 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((11:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2239291/8388608) :=
  rpow_hi 11 (by norm_num) (141/256) 141 256 (2239291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 142 256 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((12:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1067253/4194304) :=
  rpow_hi 12 (by norm_num) (141/256) 141 256 (1067253/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 142 256 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((13:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (127653/524288) :=
  rpow_hi 13 (by norm_num) (141/256) 141 256 (127653/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 142 256 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((14:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3921519/16777216) :=
  rpow_hi 14 (by norm_num) (141/256) 141 256 (3921519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 142 256 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (((15:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3775297/16777216) :=
  rpow_hi 15 (by norm_num) (141/256) 141 256 (3775297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 142 256 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((16:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (56929/262144) :=
  rpow_hi 16 (by norm_num) (141/256) 141 256 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 142 256 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (((17:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1761903/8388608) :=
  rpow_hi 17 (by norm_num) (141/256) 141 256 (1761903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 142 256 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (((18:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3414599/16777216) :=
  rpow_hi 18 (by norm_num) (141/256) 141 256 (3414599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 142 256 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((19:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1657207/8388608) :=
  rpow_hi 19 (by norm_num) (141/256) 141 256 (1657207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 142 256 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (((20:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3222087/16777216) :=
  rpow_hi 20 (by norm_num) (141/256) 141 256 (3222087/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (71/128) 142 256 (3099567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (((21:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1568327/8388608) :=
  rpow_hi 21 (by norm_num) (141/256) 141 256 (1568327/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 72 128 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 71 128 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 72 128 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 71 128 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 72 128 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 71 128 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 72 128 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 71 128 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 72 128 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (((20:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1592301/8388608) :=
  rpow_hi 20 (by norm_num) (71/128) 71 128 (1592301/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 21 (by norm_num) (9/16) 72 128 (3026713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (((21:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (774893/4194304) :=
  rpow_hi 21 (by norm_num) (71/128) 71 128 (774893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 22 (by norm_num) (9/16) 72 128 (1474269/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (((22:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1510307/8388608) :=
  rpow_hi 22 (by norm_num) (71/128) 71 128 (1510307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 23 (by norm_num) (9/16) 72 128 (2875727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (((23:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1473523/8388608) :=
  rpow_hi 23 (by norm_num) (71/128) 71 128 (1473523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (701925/4194304) ≤ (((24:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 24 (by norm_num) (9/16) 72 128 (701925/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (((24:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2878289/16777216) :=
  rpow_hi 24 (by norm_num) (71/128) 71 128 (2878289/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (2743963/16777216) ≤ (((25:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 25 (by norm_num) (9/16) 72 128 (2743963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (((25:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2813847/16777216) :=
  rpow_hi 25 (by norm_num) (71/128) 71 128 (2813847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (2684089/16777216) ≤ (((26:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 26 (by norm_num) (9/16) 72 128 (2684089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (((26:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (688323/4194304) :=
  rpow_hi 26 (by norm_num) (71/128) 71 128 (688323/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (143/256) 143 256 (11391117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 142 256 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (143/256) 143 256 (4541223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 142 256 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (143/256) 143 256 (3867077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 142 256 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (143/256) 143 256 (6827779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 142 256 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (143/256) 143 256 (3083325/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 142 256 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (143/256) 143 256 (5657873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 142 256 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (143/256) 143 256 (5251209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 142 256 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp388 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (143/256) 143 256 (4916837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp389 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 142 256 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp390 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (143/256) 143 256 (4635813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp391 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 142 256 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp392 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (143/256) 143 256 (4395459/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp393 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 142 256 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp394 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (143/256) 143 256 (2093465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp395 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 142 256 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp396 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (143/256) 143 256 (2001925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp397 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 142 256 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp398 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (143/256) 143 256 (1920745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp399 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 142 256 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp400 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (143/256) 143 256 (3696259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp401 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 142 256 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp402 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (143/256) 143 256 (3565379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp403 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 142 256 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp404 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (143/256) 143 256 (861665/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp405 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 142 256 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp406 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (143/256) 143 256 (3338353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp407 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 142 256 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp408 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (143/256) 143 256 (809759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp409 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 142 256 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp410 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (143/256) 143 256 (786887/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp411 : (((20:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1592301/8388608) :=
  rpow_hi 20 (by norm_num) (71/128) 142 256 (1592301/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp412 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (143/256) 143 256 (3062923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp413 : (((21:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (774893/4194304) :=
  rpow_hi 21 (by norm_num) (71/128) 142 256 (774893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp414 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 144 256 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp415 : (((2:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (5695561/8388608) :=
  rpow_hi 2 (by norm_num) (143/256) 143 256 (5695561/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp416 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 144 256 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp417 : (((3:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (9082451/16777216) :=
  rpow_hi 3 (by norm_num) (143/256) 143 256 (9082451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp418 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 144 256 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp419 : (((4:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (7734159/16777216) :=
  rpow_hi 4 (by norm_num) (143/256) 143 256 (7734159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp420 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 144 256 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp421 : (((5:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (853473/2097152) :=
  rpow_hi 5 (by norm_num) (143/256) 143 256 (853473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp422 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 144 256 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp423 : (((6:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (6166655/16777216) :=
  rpow_hi 6 (by norm_num) (143/256) 143 256 (6166655/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp424 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 144 256 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp425 : (((7:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2828939/8388608) :=
  rpow_hi 7 (by norm_num) (143/256) 143 256 (2828939/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp426 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 144 256 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp427 : (((8:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2625607/8388608) :=
  rpow_hi 8 (by norm_num) (143/256) 143 256 (2625607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp428 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 144 256 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp429 : (((9:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2458421/8388608) :=
  rpow_hi 9 (by norm_num) (143/256) 143 256 (2458421/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp430 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 144 256 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp431 : (((10:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2317909/8388608) :=
  rpow_hi 10 (by norm_num) (143/256) 143 256 (2317909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp432 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 144 256 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp433 : (((11:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (549433/2097152) :=
  rpow_hi 11 (by norm_num) (143/256) 143 256 (549433/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp434 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 144 256 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp435 : (((12:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4186935/16777216) :=
  rpow_hi 12 (by norm_num) (143/256) 143 256 (4186935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp436 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 144 256 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp437 : (((13:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4003855/16777216) :=
  rpow_hi 13 (by norm_num) (143/256) 143 256 (4003855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp438 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 144 256 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp439 : (((14:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3841495/16777216) :=
  rpow_hi 14 (by norm_num) (143/256) 143 256 (3841495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp440 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 144 256 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp441 : (((15:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (462033/2097152) :=
  rpow_hi 15 (by norm_num) (143/256) 143 256 (462033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp442 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 144 256 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp443 : (((16:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (445673/2097152) :=
  rpow_hi 16 (by norm_num) (143/256) 143 256 (445673/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp444 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 144 256 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp445 : (((17:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3446665/16777216) :=
  rpow_hi 17 (by norm_num) (143/256) 143 256 (3446665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp446 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 144 256 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp447 : (((18:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1669179/8388608) :=
  rpow_hi 18 (by norm_num) (143/256) 143 256 (1669179/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp448 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 144 256 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp449 : (((19:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3239041/16777216) :=
  rpow_hi 19 (by norm_num) (143/256) 143 256 (3239041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp450 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 144 256 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp451 : (((20:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3147553/16777216) :=
  rpow_hi 20 (by norm_num) (143/256) 143 256 (3147553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp452 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (141/256) 141 256 (1528651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp453 : (((22:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1547223/8388608) :=
  rpow_hi 22 (by norm_num) (35/64) 140 256 (1547223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp454 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (141/256) 141 256 (1491679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp455 : (((23:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (94379/524288) :=
  rpow_hi 23 (by norm_num) (35/64) 140 256 (94379/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1669318633/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3325898697/5000000000) := imul_px (-1669318633/2500000000) (-3325898697/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-101202473/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1584059571/10000000000) := imul_px (-101202473/625000000) (-1584059571/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (830681367/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1674101303/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-101202473/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1584059571/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5089241967/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2525615421/5000000000) := imul_px (-5089241967/10000000000) (-2525615421/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (26197589/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (21437/100000) := imul_nn (26197589/125000000) (21437/100000) hp3 hs3 (by norm_num)
  have hS3 : (-1766516499/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-425757059/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (465398/9765625) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (559640429/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4163862547/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4206411273/10000000000) := imul_nn (4163862547/10000000000) (4206411273/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (263694907/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2160034623/10000000000) := imul_nn (263694907/1250000000) (2160034623/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9364633/39062500) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2503383037/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (323265851/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (679918763/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1892454331/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3741503599/10000000000) := imul_px (-1892454331/5000000000) (-3741503599/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-900092661/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-174723867/1000000000) := imul_px (-900092661/5000000000) (-174723867/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-693781307/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-619060281/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (392970743/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (486218191/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3701868033/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1867635753/5000000000) := imul_nn (3701868033/10000000000) (1867635753/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-625428657/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-575983457/10000000000) := imul_px (-625428657/10000000000) (-575983457/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2314305419/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (78035967/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (160512829/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (15858117/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1430405113/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1378204353/10000000000) := imul_px (-1430405113/10000000000) (-1378204353/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (628915643/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (796779613/2500000000) := imul_nn (628915643/2000000000) (796779613/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (441950153/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1118946591/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (826272761/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3583571377/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2471865129/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2422790307/10000000000) := imul_px (-2471865129/10000000000) (-2422790307/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2118631567/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-413502381/2000000000) := imul_px (-2118631567/10000000000) (-413502381/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1587964823/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-325960929/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1186459477/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (94753717/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (41910209/200000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2145307181/10000000000) := imul_nn (41910209/200000000) (2145307181/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2175386783/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-265721593/1250000000) := imul_px (-2175386783/10000000000) (-265721593/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (507545627/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (168292693/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-494463653/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-76214159/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (88002277/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (44958771/200000000) := imul_nn (88002277/400000000) (44958771/200000000) hp10 hc10 (by norm_num)
  have hi10 : (439856917/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (226273559/1250000000) := imul_nn (439856917/2500000000) (226273559/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (338450319/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (617880403/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (385250181/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (750297/6250000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-581198709/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-556292247/5000000000) := imul_px (-581198709/5000000000) (-556292247/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (121805749/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2477319493/10000000000) := imul_nn (121805749/500000000) (2477319493/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (772602567/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1976817521/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1603307671/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3677794693/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-129430691/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2560282613/10000000000) := imul_px (-129430691/500000000) (-2560282613/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-217720597/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-34593017/2000000000) := imul_px (-217720597/10000000000) (-34593017/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-521704343/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-145866273/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (597778949/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (438103701/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-470561657/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-446020393/5000000000) := imul_px (-470561657/5000000000) (-446020393/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2314986313/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2275981987/10000000000) := imul_px (-2314986313/10000000000) (-2275981987/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-496133/2500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-737752939/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (42119277/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1228847621/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1418902199/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1467055597/10000000000) := imul_nn (1418902199/10000000000) (1467055597/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-476872829/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-931277027/5000000000) := imul_px (-476872829/2500000000) (-931277027/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-565629801/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8450281/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-308395721/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-633706433/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (283874221/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (574264253/2500000000) := imul_nn (283874221/1250000000) (574264253/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (79464551/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (60813077/5000000000) := imul_nn (79464551/10000000000) (60813077/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1705363967/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2288606731/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1154118333/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-512080279/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (9939347/78125000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (659768651/5000000000) := imul_nn (9939347/78125000) (659768651/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (882564881/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (904322261/5000000000) := imul_nn (882564881/5000000000) (904322261/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2977600383/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3608144033/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (611011429/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1296564243/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-483801003/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-219604783/5000000000) := imul_px (-483801003/10000000000) (-219604783/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2069126093/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2101030321/10000000000) := imul_nn (2069126093/10000000000) (2101030321/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (124689969/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3168934467/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1340068761/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (849398641/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1778110423/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-434260289/2500000000) := imul_px (-1778110423/10000000000) (-434260289/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (214110539/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (223385651/2000000000) := imul_nn (214110539/2000000000) (223385651/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (715688957/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1431893311/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3750690217/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4514522819/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-993120561/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-195564881/1000000000) := imul_px (-993120561/5000000000) (-195564881/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-207947751/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-372202477/10000000000) := imul_px (-207947751/5000000000) (-372202477/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-254110433/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-523755499/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (666958943/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2071160171/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171059308552257602587/4096000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (171059308552257602587/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (532645/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4151/1024) (1317/131072) (by norm_num) hx20
  have hc20r : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-604095173/1000000000) := cos_encl2 _ (4151/1024) (isub (-6200178907/10000000000) (-604095173/1000000000) (imul_py (-6120719807/10000000000) (-612041083/1000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-794591/100000000) (794591/100000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7846120893/10000000000) := sin_encl2 _ (4151/1024) (iadd (-796952101/1000000000) (-7846120893/10000000000) (imul_py (-988502569/1250000000) (-7907621351/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-30750229/5000000000) (30750229/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-604095173/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7846120893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1218950123/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1173827469/10000000000) := imul_px (-1218950123/10000000000) (-1173827469/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-78340067/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1524592919/10000000000) := imul_px (-78340067/500000000) (-1524592919/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-155593893/625000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-212197871/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14143947/80000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2617727423/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (86881536805286440297/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1086532973228102477/25600000000000000) := imul_nn (86881536805286440297/2048000000000000000) (1086532973228102477/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4952641/1048576) (4974015/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4847/1024) (10687/1048576) (by norm_num) hx21
  have hc21r : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155987899/5000000000) := cos_encl2 _ (4847/1024) (isub (108171521/10000000000) (155987899/5000000000) (imul_nn (210068203/10000000000) (52519779/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50948341/5000000000) (50948341/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997566361/5000000000) := sin_encl2 _ (4847/1024) (iadd (-1999986841/2000000000) (-4997566361/5000000000) (imul_py (-1999558619/2000000000) (-1249659229/1250000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-214111/1000000000) (214111/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (155987899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4997566361/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (5116393/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (29865343/5000000000) := imul_nn (5116393/2500000000) (29865343/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1914580981/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-378206973/2000000000) := imul_px (-1914580981/10000000000) (-378206973/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-617259179/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-818926141/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-73293803/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (363346279/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (88209078491459353301/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176501615129264421513/4096000000000000000) := imul_nn (88209078491459353301/2048000000000000000) (176501615129264421513/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2816245/524288) (2827019/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5511/1024) (5387/524288) (by norm_num) hx22
  have hc22r : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143048059/5000000000) := cos_encl2 _ (5511/1024) (isub (3062312207/5000000000) (3143048059/5000000000) (imul_nn (6205196481/10000000000) (6205524051/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-80572067/10000000000) (80572067/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-243046087/312500000) := sin_encl2 _ (5511/1024) (iadd (-3952705419/5000000000) (-243046087/312500000) (imul_py (-7841649779/10000000000) (-7841235843/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-63761059/10000000000) (63761059/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3143048059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-243046087/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1129644447/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1173512897/10000000000) := imul_nn (1129644447/10000000000) (1173512897/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1475812873/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1434501221/10000000000) := imul_px (-1475812873/10000000000) (-1434501221/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1339392269/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-92867877/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1622400479/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-707808663/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (44738799219971607311/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179039855223821613747/4096000000000000000) := imul_nn (44738799219971607311/1024000000000000000) (179039855223821613747/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3141071/524288) (3151921/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12291/2048) (5425/524288) (by norm_num) hx23
  have hc23r : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9634552143/10000000000) := cos_encl2 _ (12291/2048) (isub (9576504747/10000000000) (9634552143/10000000000) (imul_nn (4802635663/5000000000) (2401446391/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-28766579/10000000000) (28766579/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2680543581/10000000000) := sin_encl2 _ (12291/2048) (iadd (-1439740789/5000000000) (-2680543581/10000000000) (imul_py (-556017399/2000000000) (-694984541/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-99394583/10000000000) (99394583/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9634552143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2680543581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1723898783/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1755723921/10000000000) := imul_nn (1723898783/10000000000) (1755723921/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-65591719/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-120633413/2500000000) := imul_px (-65591719/1250000000) (-120633413/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (192253257/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (161423067/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2147134231/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-238068463/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-590203089/10000000000) (-87114757/5000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-1496624899/500000000) (-8293163731/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (39649672009/10000000000) (40381650183/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (456348547/500000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (23621093207/10000000000) := iadd (456348547/500000000) (23621093207/10000000000) (iadd (-30522701069/10000000000) (-1047534811/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5357745307/10000000000) (4500692651/2500000000) hT hS23 (by norm_num)
  have f2 := imul_nx (539373861/10000000000) (490653721/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-1508609537/1250000000) (-2774568499/2500000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (15474711861/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (29532273039/10000000000) := isub (15474711861/10000000000) (29532273039/10000000000) (isub (875287573/2000000000) (17463396743/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-802420699/10000000000) (-195285409/2500000000) hM hr23 (by norm_num)
  have u2 := imul_px (-1828785521/2500000000) (-6723663489/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-8117562783/10000000000) (-60038441/80000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4804189411/2000000000) (4895194903/2000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (218648061/10000000000) (239819723/10000000000) hM hi23 (by norm_num)
  have hYI := isub (5945281833/2500000000) (12128663227/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1945923257471/10000000000) (-486011686921/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2394920349/2000000000) (6534690857/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-170825200579/5000000000) (-167566991121/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-685794571/10000000000) (-577814831/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-342336195729/10000000000) (-335711797073/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2064300137/10000000000) (2294622611/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (93806797681/10000000000) (255272903/25000000) hw hi23 (by norm_num)
  have hZI := isub (-100044861063/10000000000) (-9151217507/1000000000) g3 g4 (by norm_num)
  have hPR2 : (5819512483/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (26463527509/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2983567253/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (8655071761/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5819512483/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2983567253/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (139/256) (35/64) (57101/4096) (1528673/8388608) (5819512483/5000000000) (2983567253/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6688600149/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3331182331/5000000000) := imul_px (-6688600149/10000000000) (-3331182331/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1654170837/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-808259161/5000000000) := imul_px (-1654170837/10000000000) (-808259161/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3311399851/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1668817669/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1654170837/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-808259161/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp70 rp71 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt69.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt69.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt69.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt69.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1025093499/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-254374103/500000000) := imul_px (-1025093499/2000000000) (-254374103/500000000) hp3 hc3 (by norm_num)
  have hi3 : (2069962711/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2118060811/10000000000) := imul_nn (2069962711/10000000000) (2118060811/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-453516911/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-874923361/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (207895937/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (501542489/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp73 rp74 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt72.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt72.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt72.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt72.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1041568003/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1052316633/2500000000) := imul_nn (1041568003/2500000000) (1052316633/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2159982061/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2210683933/10000000000) := imul_nn (2159982061/10000000000) (2210683933/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (147012773/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (245941981/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (515154787/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1356113211/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp76 rp77 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt75.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt75.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt75.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt75.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3790202039/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2927093/7812500) := imul_px (-3790202039/10000000000) (-2927093/7812500) hp5 hc5 (by norm_num)
  have hi5 : (-924905269/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-56170493/312500000) := imul_px (-924905269/5000000000) (-56170493/312500000) hp5 hs5 (by norm_num)
  have hS5 : (-1437997671/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-128725923/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (725963397/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (457385323/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp79 rp80 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt78.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt78.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt78.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt78.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (233437163/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (753608357/2000000000) := imul_nn (233437163/625000000) (753608357/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-585440889/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-268280399/5000000000) := imul_px (-585440889/10000000000) (-268280399/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2296996937/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (496156511/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (35130627/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (47276231/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp82 rp83 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-74065843/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-22335701/156250000) := imul_px (-74065843/500000000) (-22335701/156250000) hp7 hc7 (by norm_num)
  have hi7 : (630070267/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (638644159/2000000000) := imul_nn (630070267/2000000000) (638644159/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (815680077/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1051297691/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3290873843/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3571430643/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp85 rp86 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1231569501/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2413282179/10000000000) := imul_px (-1231569501/5000000000) (-2413282179/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1084732087/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-52947163/250000000) := imul_px (-1084732087/5000000000) (-52947163/250000000) hp8 hs8 (by norm_num)
  have hS8 : (-65898357/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-170248061/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1121409669/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1453544123/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp88 rp89 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt87.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt87.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt87.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt87.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (134076821/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (137201693/625000000) := imul_nn (134076821/625000000) (137201693/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-2162657099/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-211246189/1000000000) := imul_px (-2162657099/10000000000) (-211246189/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (497770211/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4166213/50000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-104124743/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-658917767/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp91 rp92 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt90.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt90.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt90.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt90.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (438471893/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (448159261/2000000000) := imul_nn (438471893/2000000000) (448159261/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (72369531/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (372029353/2000000000) := imul_nn (72369531/400000000) (372029353/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (672532419/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (614807781/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (153598169/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (600614499/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp94 rp95 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt93.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt93.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt93.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt93.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1212425193/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-580588707/5000000000) := imul_px (-1212425193/10000000000) (-580588707/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (488072413/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2482831077/10000000000) := imul_nn (488072413/2000000000) (2482831077/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1477704483/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1912861491/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (320835291/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (147362403/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp97 rp98 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt96.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt96.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt96.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt96.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2610685031/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-516281767/2000000000) := imul_px (-2610685031/10000000000) (-516281767/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-16369437/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-8652209/400000000) := imul_px (-16369437/625000000) (-8652209/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-283245137/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-41784209/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1473220959/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (69355097/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp100 rp101 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt99.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt99.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt99.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt99.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-910350901/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-430878471/5000000000) := imul_px (-910350901/10000000000) (-430878471/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1176673503/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2314811293/10000000000) := imul_px (-1176673503/5000000000) (-2314811293/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2043331449/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-765152143/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2316777/39062500) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1152943557/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt102.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt102.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt102.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt102.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1465823013/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (757351983/5000000000) := imul_nn (1465823013/10000000000) (757351983/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-190235617/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-928187841/5000000000) := imul_px (-190235617/1000000000) (-928187841/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-144377109/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-48751/31250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-654630629/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-5627457/80000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp106 rp107 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt105.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt105.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt105.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt105.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2292558449/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2319652597/10000000000) := imul_nn (2292558449/10000000000) (2319652597/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (121590701/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (161141/9765625) := imul_nn (121590701/10000000000) (161141/9765625) hp15 hs15 (by norm_num)
  have hS15 : (1715050013/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2304052277/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1187670557/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-538423741/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp109 rp110 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt108.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt108.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt108.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt108.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (313086237/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1300176609/10000000000) := imul_nn (313086237/2500000000) (1300176609/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (180854701/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (185212499/1000000000) := imul_nn (180854701/1000000000) (185212499/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2967394961/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1802114443/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (620876453/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1313701249/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp112 rp113 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt111.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt111.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt111.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt111.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-132026517/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-120811059/2500000000) := imul_px (-132026517/2500000000) (-120811059/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (520719283/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (528913869/2500000000) := imul_nn (520719283/2500000000) (528913869/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2439288893/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (62419693/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (540750717/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (137174269/400000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp115 rp116 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-454708947/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-355540551/2000000000) := imul_px (-454708947/2500000000) (-355540551/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (6553987/62500000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1095589239/10000000000) := imul_nn (6553987/62500000) (1095589239/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (124090621/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (268656379/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (750478301/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1131236491/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp118 rp119 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt117.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt117.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt117.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt117.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-500392589/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-985013137/5000000000) := imul_px (-500392589/2500000000) (-985013137/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-5732463/125000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-207199629/5000000000) := imul_px (-5732463/125000000) (-207199629/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1381117251/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-626744379/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (658758893/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2055273353/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp121 rp122 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt120.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt120.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt120.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt120.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-150298651/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1157010821/10000000000) := imul_px (-150298651/1250000000) (-1157010821/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1608268043/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-3058969/19531250) := imul_px (-1608268043/10000000000) (-3058969/19531250) hp20 hs20 (by norm_num)
  have hS20 : (-2583506459/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1114847/6250000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (842763211/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1272177289/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp124 rp125 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt123.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt123.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt123.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt123.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (11787153/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (99297539/10000000000) := imul_nn (11787153/2000000000) (99297539/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1936682411/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-76482989/400000000) := imul_px (-1936682411/10000000000) (-76482989/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-1262285347/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1684457661/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-251155989/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (632279853/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp127 rp128 h1 h2
  have hx22r : (176501615129159355673/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (22073134159438140033/512000000000000000) := imul_nn (176501615129159355673/4096000000000000000) (22073134159438140033/512000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5654025/1048576) (5675511/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (1383/256) (10743/1048576) (by norm_num) hx22
  have hc22r : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (402752661/625000000) := cos_encl2 _ (1383/256) (isub (6285669323/10000000000) (402752661/625000000) (imul_nn (159117223/250000000) (6365022979/10000000000) pt126.1 hd22.1 (by norm_num)) (imul_nx (-79019597/10000000000) (79019597/10000000000) pt126.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7647131541/10000000000) := sin_encl2 _ (1383/256) (iadd (-7777959769/10000000000) (-7647131541/10000000000) (imul_py (-7712748051/10000000000) (-7712343259/10000000000) pt126.2 hd22.1 (by norm_num)) (imul_px (-32605859/5000000000) (32605859/5000000000) pt126.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (402752661/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7647131541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1173431347/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (121761223/1000000000) := imul_nn (1173431347/10000000000) (121761223/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1469658033/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-178449251/1250000000) := imul_px (-1469658033/10000000000) (-178449251/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-1351139347/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-466845431/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-860407011/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-159062831/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp130 rp131 h1 h2
  have hx23r : (89519927611858245403/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (22390564195956465627/512000000000000000) := imul_nn (89519927611858245403/2048000000000000000) (22390564195956465627/512000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1575873/262144) (1581375/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12333/2048) (2751/262144) (by norm_num) hx23
  have hc23r : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9687876779/10000000000) := cos_encl2 _ (12333/2048) (isub (2408285407/2500000000) (9687876779/10000000000) (imul_nn (483012161/500000000) (9660775187/10000000000) pt129.1 hd23.1 (by norm_num)) (imul_nx (-3387699/1250000000) (3387699/1250000000) pt129.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1240498969/5000000000) := sin_encl2 _ (12333/2048) (iadd (-2683904981/10000000000) (-1240498969/5000000000) (imul_py (-2582522563/10000000000) (-645595089/2500000000) pt129.2 hd23.1 (by norm_num)) (imul_px (-50691209/5000000000) (50691209/5000000000) pt129.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9687876779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1240498969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (219433001/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1787197677/10000000000) := imul_nn (219433001/1250000000) (1787197677/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-495120743/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-113029133/2500000000) := imul_px (-495120743/10000000000) (-113029133/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (404324661/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (660176123/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-443186953/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1247430687/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp133 rp134 h1 h2
  have hx24r : (181470051766644104101/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22694482402521087863/512000000000000000) := imul_nn (181470051766644104101/4096000000000000000) (22694482402521087863/512000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (168773/524288) (179899/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (681/2048) (5563/524288) (by norm_num) hx24
  have hc24r : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9486864701/10000000000) := cos_encl2 _ (681/2048) (isub (1883412263/2000000000) (9486864701/10000000000) (imul_nn (2362924241/2500000000) (2363057263/2500000000) pt132.1 hd24.1 (by norm_num)) (imul_px (-34635649/10000000000) (34635649/10000000000) pt132.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (841137361/2500000000) := sin_encl2 _ (681/2048) (iadd (197736151/625000000) (841137361/2500000000) (imul_nn (3264072053/10000000000) (3264255807/10000000000) pt132.2 hd24.1 (by norm_num)) (imul_px (-100293637/10000000000) (100293637/10000000000) pt132.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9486864701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (841137361/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (838442763/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1710420611/10000000000) := imul_nn (838442763/5000000000) (1710420611/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (563370467/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (303303299/5000000000) := imul_nn (563370467/10000000000) (303303299/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2081210187/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3030772857/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-826282149/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-640824089/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp136 rp137 h1 h2
  have hx25r : (22975128559468148107/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22985992265390235959/512000000000000000) := imul_nn (22975128559468148107/512000000000000000) (22985992265390235959/512000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (233569/262144) (239263/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1847/2048) (2847/262144) (by norm_num) hx25
  have hc25r : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143376247/5000000000) := cos_encl2 _ (1847/2048) (isub (305799549/500000000) (3143376247/5000000000) (imul_nn (6201188869/10000000000) (1240310921/2000000000) pt135.1 hd25.1 (by norm_num)) (imul_px (-85197889/10000000000) (85197889/10000000000) pt135.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7912141017/10000000000) := sin_encl2 _ (1847/2048) (iadd (1944243777/2500000000) (7912141017/10000000000) (imul_nn (392216337/500000000) (1568957877/2000000000) pt135.2 hd25.1 (by norm_num)) (imul_px (-4209477/625000000) (4209477/625000000) pt135.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (3143376247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (7912141017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (133149273/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (554395473/5000000000) := imul_nn (133149273/1250000000) (554395473/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (270896039/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1395459791/10000000000) := imul_nn (270896039/2000000000) (1395459791/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3146404371/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4139563803/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-298084103/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (377317851/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1908080191/10000000000) (-719002561/5000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-1039364541/2500000000) (5262552293/5000000000) hT hI25 (by norm_num)
  have e3 := icmul (133149273/50000000) (554395473/200000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (4112863249/2000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (18403436557/5000000000) := iadd (4112863249/2000000000) (18403436557/5000000000) (iadd (-1213107671/2000000000) (1135887433/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (43862997067/10000000000) (57735595933/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-173919947/5000000000) (68699071/5000000000) hM hI25 (by norm_num)
  have f3 := icmul (270896039/80000000) (1395459791/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (176782083/200000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (3027678869/1250000000) := isub (176782083/200000000) (3027678869/1250000000) (isub (1749023957/400000000) (58083435827/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-511083327/10000000000) (-486827029/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (3776473321/2000000000) (155702787/80000000) hT hi25 (by norm_num)
  have hY := iadd (9185641639/5000000000) (9488010673/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7424762341/5000000000) (15464601847/10000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-160804937/2500000000) (-19344993/312500000) hM hi25 (by norm_num)
  have hYI := isub (7734282229/5000000000) (3221564319/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947764930727/10000000000) (-1945887551903/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2722787857/2500000000) (11985931397/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-215966412013/10000000000) (-2072748103/100000000) hw hr25 (by norm_num)
  have g2 := imul_nn (147518489/1000000000) (1672588533/10000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-214491227123/10000000000) (-205602221767/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (232023823/2000000000) (664494611/5000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-54360552863/2000000000) (-131783307537/5000000000) hw hi25 (by norm_num)
  have hZI := isub (264726734189/10000000000) (273131753537/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5180667407/5000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (1683493171/625000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1667615799/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (8698793951/5000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5180667407/5000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1667615799/10000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (69/128) (139/256) (7141/512) (739747/4194304) (5180667407/5000000000) (1667615799/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3335257499/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3322174811/5000000000) := imul_px (-3335257499/5000000000) (-3322174811/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1649698163/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-322429451/2000000000) := imul_px (-1649698163/10000000000) (-322429451/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1664742501/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1677825189/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1649698163/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-322429451/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt69.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt69.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt69.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt69.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1275879863/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1266424007/2500000000) := imul_px (-1275879863/2500000000) (-1266424007/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2061098547/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2108990947/10000000000) := imul_nn (2061098547/10000000000) (2108990947/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-35480689/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-34200913/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6428131/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (124210923/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt72.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt72.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt72.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt72.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4143771483/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2093267113/5000000000) := imul_nn (4143771483/10000000000) (2093267113/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2148316779/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2198745049/10000000000) := imul_nn (2148316779/10000000000) (2198745049/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2369737033/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19347567/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2559717163/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2695588741/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt75.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt75.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt75.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt75.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-941612097/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1861598871/5000000000) := imul_px (-941612097/2500000000) (-1861598871/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-919108777/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-446547677/2500000000) := imul_px (-919108777/5000000000) (-446547677/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-279342271/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-623354583/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (721499609/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (909398033/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt78.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt78.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt78.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt78.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3708944541/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (467720131/1250000000) := imul_nn (3708944541/10000000000) (467720131/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-581357649/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-106563701/2000000000) := imul_px (-581357649/10000000000) (-106563701/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1156116593/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1247525941/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3503549/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (47072441/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-147009983/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-354665079/2500000000) := imul_px (-147009983/1000000000) (-354665079/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3126495799/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3169040653/10000000000) := imul_nn (3126495799/10000000000) (3169040653/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (210533339/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (538195783/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3266637759/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3545620181/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-152700769/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2393758837/10000000000) := imul_px (-152700769/625000000) (-2393758837/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-430382659/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-420150583/2000000000) := imul_px (-430382659/2000000000) (-420150583/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-400269737/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1317367271/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (69670279/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (722433633/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt87.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt87.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt87.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt87.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (531723889/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (87058647/400000000) := imul_nn (531723889/2500000000) (87058647/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-268021817/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-418881669/2000000000) := imul_px (-268021817/1250000000) (-418881669/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (16431769/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (107387363/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-128681259/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-649541079/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt90.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt90.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt90.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt90.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2172728473/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (111036599/500000000) := imul_nn (2172728473/10000000000) (111036599/500000000) hp10 hc10 (by norm_num)
  have hi10 : (56032433/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1800284/9765625) := imul_nn (56032433/312500000) (1800284/9765625) hp10 hs10 (by norm_num)
  have hS10 : (2698545081/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (769957721/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (95448473/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1193949737/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt93.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt93.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt93.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt93.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-120112169/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1150351591/10000000000) := imul_px (-120112169/1000000000) (-1150351591/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2417610221/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1229841757/5000000000) := imul_nn (2417610221/10000000000) (1229841757/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1497423391/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1929479293/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (636239601/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3653633251/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt96.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt96.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt96.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt96.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1292733257/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2556473021/10000000000) := imul_px (-1292733257/5000000000) (-2556473021/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-129690501/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-107107883/5000000000) := imul_px (-129690501/5000000000) (-107107883/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1088043123/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-9796777/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2921817003/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (687883497/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt99.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt99.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt99.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt99.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-180255077/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-170633157/2000000000) := imul_px (-180255077/2000000000) (-170633157/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-23298859/100000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1145867063/5000000000) := imul_px (-23298859/100000000) (-1145867063/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-497329627/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1480159513/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (591931103/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1147683359/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt102.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt102.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt102.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt102.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (90674343/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1499169301/10000000000) := imul_nn (90674343/625000000) (1499169301/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-94142289/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-918668319/5000000000) := imul_px (-94142289/500000000) (-918668319/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-26926451/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (4752447/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1290914677/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-689653279/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt105.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt105.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt105.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt105.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (28355437/125000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1147621871/5000000000) := imul_nn (28355437/125000000) (1147621871/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (6015563/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (163272061/10000000000) := imul_nn (6015563/500000000) (163272061/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (86495297/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (231425353/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1170603417/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-263190609/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt108.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt108.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt108.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt108.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (309713643/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (643085629/5000000000) := imul_nn (309713643/2500000000) (643085629/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (894532587/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (366434823/2000000000) := imul_nn (894532587/5000000000) (366434823/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (46386883/156250000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (900106197/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (618461757/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1305792897/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt111.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt111.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt111.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt111.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-522293629/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-238962823/5000000000) := imul_px (-522293629/10000000000) (-238962823/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (411990593/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (523092539/2500000000) := imul_nn (411990593/2000000000) (523092539/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2446466883/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1561249571/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1339207361/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3398163053/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1798415937/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1757744563/10000000000) := imul_px (-1798415937/10000000000) (-1757744563/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (259216227/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (108328919/1000000000) := imul_nn (259216227/2500000000) (108328919/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (324025473/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1364754579/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (371527963/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4481452243/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt117.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt117.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt117.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt117.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-197868059/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1947497399/10000000000) := imul_px (-197868059/1000000000) (-1947497399/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-453352569/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-20483013/500000000) := imul_px (-453352569/10000000000) (-20483013/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-332657411/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-29137141/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3261927061/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4071791983/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt120.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt120.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt120.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt120.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1188400657/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1143550289/10000000000) := imul_px (-1188400657/10000000000) (-1143550289/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-198694689/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1547971227/10000000000) := imul_px (-198694689/1250000000) (-1547971227/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2519030301/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1726293109/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1672369549/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (630955189/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt123.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt123.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt123.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt123.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (1819969/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (49061813/5000000000) := imul_nn (1819969/312500000) (49061813/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-478446649/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-377893921/2000000000) := imul_px (-478446649/2500000000) (-377893921/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2460791293/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1628169483/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-241417047/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (634351151/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (176501615129159355673/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (22073134159438140033/512000000000000000) := imul_nn (176501615129159355673/4096000000000000000) (22073134159438140033/512000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5654025/1048576) (5675511/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (1383/256) (10743/1048576) (by norm_num) hx22
  have hc22r : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (402752661/625000000) := cos_encl2 _ (1383/256) (isub (6285669323/10000000000) (402752661/625000000) (imul_nn (159117223/250000000) (6365022979/10000000000) pt126.1 hd22.1 (by norm_num)) (imul_nx (-79019597/10000000000) (79019597/10000000000) pt126.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7647131541/10000000000) := sin_encl2 _ (1383/256) (iadd (-7777959769/10000000000) (-7647131541/10000000000) (imul_py (-7712748051/10000000000) (-7712343259/10000000000) pt126.2 hd22.1 (by norm_num)) (imul_px (-32605859/5000000000) (32605859/5000000000) pt126.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (402752661/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7647131541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (579674031/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1202998957/10000000000) := imul_nn (579674031/5000000000) (1202998957/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1452019811/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-282092063/2000000000) := imul_px (-1452019811/10000000000) (-282092063/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1301443231/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-212585263/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-846718429/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-194027291/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89519927611858245403/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (22390564195956465627/512000000000000000) := imul_nn (89519927611858245403/2048000000000000000) (22390564195956465627/512000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1575873/262144) (1581375/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12333/2048) (2751/262144) (by norm_num) hx23
  have hc23r : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9687876779/10000000000) := cos_encl2 _ (12333/2048) (isub (2408285407/2500000000) (9687876779/10000000000) (imul_nn (483012161/500000000) (9660775187/10000000000) pt129.1 hd23.1 (by norm_num)) (imul_nx (-3387699/1250000000) (3387699/1250000000) pt129.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1240498969/5000000000) := sin_encl2 _ (12333/2048) (iadd (-2683904981/10000000000) (-1240498969/5000000000) (imul_py (-2582522563/10000000000) (-645595089/2500000000) pt129.2 hd23.1 (by norm_num)) (imul_px (-50691209/5000000000) (50691209/5000000000) pt129.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9687876779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1240498969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (867047089/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (882720689/5000000000) := imul_nn (867047089/5000000000) (882720689/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-489093433/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-446612771/10000000000) := imul_px (-489093433/10000000000) (-446612771/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (432650947/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (335067713/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2182530291/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-244544387/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp138 rp139 h1 h2
  have hx24r : (181470051766644104101/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22694482402521087863/512000000000000000) := imul_nn (181470051766644104101/4096000000000000000) (22694482402521087863/512000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (168773/524288) (179899/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (681/2048) (5563/524288) (by norm_num) hx24
  have hc24r : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9486864701/10000000000) := cos_encl2 _ (681/2048) (isub (1883412263/2000000000) (9486864701/10000000000) (imul_nn (2362924241/2500000000) (2363057263/2500000000) pt132.1 hd24.1 (by norm_num)) (imul_px (-34635649/10000000000) (34635649/10000000000) pt132.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (841137361/2500000000) := sin_encl2 _ (681/2048) (iadd (197736151/625000000) (841137361/2500000000) (imul_nn (3264072053/10000000000) (3264255807/10000000000) pt132.2 hd24.1 (by norm_num)) (imul_px (-100293637/10000000000) (100293637/10000000000) pt132.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9486864701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (841137361/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (414049277/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (422329541/2500000000) := imul_nn (414049277/2500000000) (422329541/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (556419937/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (299561271/5000000000) := imul_nn (556419937/10000000000) (299561271/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (417769611/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (378698627/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-813055177/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-623599393/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-276923371/2000000000) (-473254637/5000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-22679793043/10000000000) (-8693395737/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (1242147831/312500000) (1266988623/312500000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (7842160347/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (1236149237/400000000) := iadd (7842160347/5000000000) (1236149237/400000000) (iadd (-12032204949/5000000000) (-9639905011/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (29119949411/10000000000) (42254482741/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (141284237/5000000000) (46448953/625000000) hM hI24 (by norm_num)
  have f3 := icmul (1669259811/1250000000) (898683813/625000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (2799565031/2000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (28617835779/10000000000) := isub (2799565031/2000000000) (28617835779/10000000000) (isub (28376766163/10000000000) (41971914267/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-772071193/10000000000) (-375232157/5000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (7756868853/10000000000) (2089030309/2500000000) hT hi24 (by norm_num)
  have hY := iadd (349239883/500000000) (3802828461/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23088503677/10000000000) (23561369159/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-10952709/400000000) (-252127783/10000000000) hM hi24 (by norm_num)
  have hYI := isub (1167031573/500000000) (5958796721/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947761573793/10000000000) (-1945884194969/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11980266571/10000000000) (3268890381/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-13161556023/400000000) (-322276777621/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (666605917/10000000000) (391693183/5000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-164186147329/5000000000) (-64298678251/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (496042071/2500000000) (2208878359/10000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-116694786531/10000000000) (-108272876117/10000000000) hw hi24 (by norm_num)
  have hZI := isub (110257044401/10000000000) (11890366489/1000000000) g3 g4 (by norm_num)
  have hPR2 : (5370655327/5000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (13147517799/5000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4810681/19531250) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (17360379997/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5370655327/5000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4810681/19531250)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (139/256) (35/64) (7141/512) (2987505/16777216) (5370655327/5000000000) (4810681/19531250) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6673842407/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1657568663/2500000000) := imul_px (-6673842407/10000000000) (-1657568663/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-31080201/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-756533813/5000000000) := imul_px (-31080201/200000000) (-756533813/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3326157593/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (842431337/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-31080201/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-756533813/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt143.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2517922067/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4976887149/10000000000) := imul_px (-2517922067/5000000000) (-4976887149/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2152089421/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (68982879/312500000) := imul_nn (2152089421/10000000000) (68982879/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-1709686541/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1607161801/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (598079371/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (347192251/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4156603237/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4221249029/10000000000) := imul_nn (4156603237/10000000000) (4221249029/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2011470689/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1036528367/5000000000) := imul_nn (2011470689/10000000000) (1036528367/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (305864587/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (653521807/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (130477503/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (691860309/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3797488997/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-186610873/500000000) := imul_px (-3797488997/10000000000) (-186610873/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-106705473/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-823017303/5000000000) := imul_px (-106705473/625000000) (-823017303/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1350572301/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-139766279/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (225565623/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (112140663/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3634743173/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3694349277/10000000000) := imul_nn (3634743173/10000000000) (3694349277/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-709297293/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-65546957/1000000000) := imul_px (-709297293/10000000000) (-65546957/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (285521359/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (515243809/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (192965199/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23296853/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1337578271/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1276494569/10000000000) := imul_px (-1337578271/10000000000) (-1276494569/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1566168443/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1598763571/5000000000) := imul_nn (1566168443/5000000000) (1598763571/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (946592601/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (324931119/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (665060417/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1831732101/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2507336887/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-609881779/2500000000) := imul_px (-2507336887/10000000000) (-609881779/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2034288817/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-122978501/625000000) := imul_px (-2034288817/10000000000) (-122978501/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-780372143/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-14247533/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (322753317/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (847904093/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1997956069/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2064825127/10000000000) := imul_nn (1997956069/10000000000) (2064825127/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-138514581/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2148977709/10000000000) := imul_px (-138514581/625000000) (-2148977709/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (437211783/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (925022487/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-231305007/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-453169523/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp165 rp166 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2213981067/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1140447461/5000000000) := imul_nn (2213981067/10000000000) (1140447461/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (331983253/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1725492101/10000000000) := imul_nn (331983253/2000000000) (1725492101/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (53023857/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3205917409/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (734696237/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (636161289/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt167.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt167.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt167.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt167.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1073982437/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1014648937/10000000000) := imul_px (-1073982437/10000000000) (-1014648937/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1212714967/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (622106391/2500000000) := imul_nn (1212714967/5000000000) (622106391/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1577210413/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (273908559/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3160126171/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1880374071/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp171 rp172 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt170.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt170.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt170.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt170.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-513579877/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2516625707/10000000000) := imul_px (-513579877/2000000000) (-2516625707/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-131869849/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-87198001/10000000000) := imul_px (-131869849/10000000000) (-87198001/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-247672243/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-65071447/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1514128161/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3673550141/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp174 rp175 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-503801249/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-474895157/5000000000) := imul_px (-503801249/5000000000) (-474895157/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2260434619/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-54973073/250000000) := imul_px (-2260434619/10000000000) (-54973073/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-199829147/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1275147549/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (767821703/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1474627221/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt176.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt176.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt176.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt176.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (331194411/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (69340743/500000000) := imul_nn (331194411/2500000000) (69340743/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1936146047/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-936290279/5000000000) := imul_px (-1936146047/10000000000) (-936290279/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-336756913/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (111667311/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-146040543/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-397953337/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt179.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt179.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt179.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt179.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2226239743/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (90970941/400000000) := imul_nn (2226239743/10000000000) (90970941/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-1419373/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (19627107/5000000000) := imul_px (-1419373/10000000000) (19627107/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1552725917/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (596485209/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1169743717/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-358699123/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp183 rp184 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt182.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (654062363/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (273838889/2000000000) := imul_nn (654062363/5000000000) (273838889/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (209911523/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1741471307/10000000000) := imul_nn (209911523/1250000000) (1741471307/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2860850643/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3755135281/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (509548467/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (172846523/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt185.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt185.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt185.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt185.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-100093631/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-44110343/1250000000) := imul_px (-100093631/2500000000) (-44110343/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (2039987291/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2092950977/10000000000) := imul_nn (2039987291/10000000000) (2092950977/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2460476119/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3402252537/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1274767879/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3475723161/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp189 rp190 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt188.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt188.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt188.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt188.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-171608447/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1655937099/10000000000) := imul_px (-171608447/1000000000) (-1655937099/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (555685271/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (146212199/1250000000) := imul_nn (555685271/5000000000) (146212199/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (744391649/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (873157719/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (36609063/100000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4645420753/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt191.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt191.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt191.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt191.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-494126143/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1925471083/10000000000) := imul_px (-494126143/2500000000) (-1925471083/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-167034303/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-3611247/125000000) := imul_px (-167034303/5000000000) (-3611247/125000000) hp19 hs19 (by norm_num)
  have hS19 : (-1232112923/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-35831129/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1663418847/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4356520993/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp195 rp196 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170897539009485638689/4096000000000000000) := imul_nn (8540832711899742699/204800000000000000) (170897539009485638689/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4219629/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8221/2048) (10477/1048576) (by norm_num) hx20
  have hc20r : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6351764969/10000000000) := cos_encl2 _ (8221/2048) (isub (-1301030857/2000000000) (-6351764969/10000000000) (imul_py (-257144803/400000000) (-6428299179/10000000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-7653421/1000000000) (7653421/1000000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595205251/10000000000) := sin_encl2 _ (8221/2048) (iadd (-3862026297/5000000000) (-7595205251/10000000000) (imul_py (-7659820099/10000000000) (-3829718873/5000000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-12846499/2000000000) (12846499/2000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6351764969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595205251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1264029387/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-150708941/1250000000) := imul_px (-1264029387/10000000000) (-150708941/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-750437963/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-28833947/200000000) := imul_px (-750437963/5000000000) (-28833947/200000000) hp20 hs20 (by norm_num)
  have hS20 : (-249614231/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1384827173/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (228245221/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2914823643/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp198 rp199 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1085505446905370519/25600000000000000) := imul_nn (8679933469946793331/204800000000000000) (1085505446905370519/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (613845/131072) (616491/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2403/512) (1323/131072) (by norm_num) hx21
  have hc21r : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89356259/10000000000) := cos_encl2 _ (2403/512) (isub (-18200199/625000000) (-89356259/10000000000) (imul_py (-190284569/10000000000) (-95137437/5000000000) pt197.1 hd21.1 (by norm_num)) (imul_nx (-20183723/2000000000) (20183723/2000000000) pt197.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999575943/1000000000) := sin_encl2 _ (2403/512) (iadd (-100001101/100000000) (-999575943/1000000000) (imul_py (-4999094713/5000000000) (-1249710013/1250000000) pt197.2 hd21.1 (by norm_num)) (imul_nx (-960337/5000000000) (960337/5000000000) pt197.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-89356259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-999575943/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-55094441/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-8254221/5000000000) := imul_px (-55094441/10000000000) (-8254221/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-236497443/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-92335123/500000000) := imul_px (-236497443/1250000000) (-92335123/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2551236751/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-280267123/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-4126111/625000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1068121183/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp201 rp202 h1 h2
  have hx22r : (8812562034521870423/204800000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176334698836783024011/4096000000000000000) := imul_nn (8812562034521870423/204800000000000000) (176334698836783024011/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5589929/1048576) (5611607/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10939/2048) (10839/1048576) (by norm_num) hx22
  have hc22r : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5966304869/10000000000) := cos_encl2 _ (10939/2048) (isub (5798809487/10000000000) (5966304869/10000000000) (imul_nn (2941200017/5000000000) (2941357161/5000000000) pt200.1 hd22.1 (by norm_num)) (imul_nx (-83590547/10000000000) (83590547/10000000000) pt200.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4012697243/5000000000) := sin_encl2 _ (10939/2048) (iadd (-1018430537/1250000000) (-4012697243/5000000000) (imul_py (-505414713/625000000) (-4043101687/5000000000) pt200.2 hd22.1 (by norm_num)) (imul_px (-7601111/1250000000) (7601111/1250000000) pt200.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5966304869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4012697243/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (20880623/200000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (220089057/2000000000) := imul_nn (20880623/200000000) (220089057/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-751370979/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1444910693/10000000000) := imul_px (-751370979/5000000000) (-1444910693/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1507205601/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-30089033/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-784379867/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-37678951/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp204 rp205 h1 h2
  have hx23r : (4469647004805657653/102400000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178870538536161391209/4096000000000000000) := imul_nn (4469647004805657653/102400000000000000) (178870538536161391209/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6238461/1048576) (6260483/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6103/1024) (11011/1048576) (by norm_num) hx23
  have hc23r : (9448285697/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9515515639/10000000000) := cos_encl2 _ (6103/1024) (isub (9448285697/10000000000) (9515515639/10000000000) (imul_nn (948163927/1000000000) (4741081033/5000000000) pt203.1 hd23.1 (by norm_num)) (imul_nx (-33353573/10000000000) (33353573/10000000000) pt203.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-818956843/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3076509627/10000000000) := sin_encl2 _ (6103/1024) (iadd (-818956843/2500000000) (-3076509627/10000000000) (imul_py (-3176256061/10000000000) (-1588040469/5000000000) pt203.2 hd23.1 (by norm_num)) (imul_px (-99571311/10000000000) (99571311/10000000000) pt203.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9448285697/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9515515639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-818956843/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3076509627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (103728791/625000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (342584553/2000000000) := imul_nn (103728791/625000000) (342584553/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-18427927/312500000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-33775717/625000000) := imul_px (-18427927/312500000) (-33775717/625000000) hp23 hs23 (by norm_num)
  have hS23 : (30491011/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (282406487/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1079226699/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-458600491/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2950647/16777216) := rpow_mid 24 (by norm_num) rp207 rp208 h1 h2
  have hx24r : (9060631470319299851/204800000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181298436859910446621/4096000000000000000) := imul_nn (9060631470319299851/204800000000000000) (181298436859910446621/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (271619/1048576) (293629/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (69/256) (11005/1048576) (by norm_num) hx24
  have hc24r : (9610480803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666904753/10000000000) := cos_encl2 _ (69/256) (isub (9610480803/10000000000) (9666904753/10000000000) (imul_nn (9638427347/10000000000) (9638958209/10000000000) pt206.1 hd24.1 (by norm_num)) (imul_px (-1746659/625000000) (1746659/625000000) pt206.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1280743543/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (172747441/625000000) := sin_encl2 _ (69/256) (iadd (1280743543/5000000000) (172747441/625000000) (imul_nn (166415609/625000000) (1331398199/5000000000) pt206.2 hd24.1 (by norm_num)) (imul_px (-50581329/5000000000) (50581329/5000000000) pt206.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9610480803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9666904753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1280743543/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (172747441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (103047837/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1700140447/10000000000) := imul_nn (103047837/625000000) (1700140447/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (439446407/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (7595371/156250000) := imul_nn (439446407/10000000000) (7595371/156250000) hp24 hs24 (by norm_num)
  have hS24 : (1801220447/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1556086441/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1719006991/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-215548619/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2885505/16777216) := rpow_mid 25 (by norm_num) rp210 rp211 h1 h2
  have hx25r : (1147126872087068357/25600000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (183627209181307490653/4096000000000000000) := imul_nn (1147126872087068357/25600000000000000) (183627209181307490653/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (433695/524288) (444897/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (429/512) (5601/524288) (by norm_num) hx25
  have hc25r : (3305269427/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6769720797/10000000000) := cos_encl2 _ (429/512) (isub (3305269427/5000000000) (6769720797/10000000000) (imul_nn (6689938937/10000000000) (3345160357/5000000000) pt209.1 hd25.1 (by norm_num)) (imul_px (-79400083/10000000000) (79400083/10000000000) pt209.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1472087627/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3751904223/5000000000) := sin_encl2 _ (429/512) (iadd (1472087627/2000000000) (3751904223/5000000000) (imul_nn (7431911231/10000000000) (148646707/200000000) pt209.2 hd25.1 (by norm_num)) (imul_px (-8934137/1250000000) (8934137/1250000000) pt209.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (3305269427/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (6769720797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1472087627/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (3751904223/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (69294169/625000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1164320899/10000000000) := imul_nn (69294169/625000000) (1164320899/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (77154897/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1290576267/10000000000) := imul_nn (77154897/625000000) (1290576267/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (2909927151/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4276493781/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-484528639/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (859479029/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2824273/16777216) := rpow_mid 26 (by norm_num) rp213 rp214 h1 h2
  have hx26r : (9288833229896550987/204800000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (185864633204562768907/4096000000000000000) := imul_nn (9288833229896550987/204800000000000000) (185864633204562768907/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1440039/1048576) (1463001/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2835/2048) (11481/1048576) (by norm_num) hx26
  have hc26r : (1746690387/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (980993071/5000000000) := cos_encl2 _ (2835/2048) (isub (1746690387/10000000000) (980993071/5000000000) (imul_nn (927141343/5000000000) (1854393843/10000000000) pt212.1 hd26.1 (by norm_num)) (imul_px (-107592299/10000000000) (107592299/10000000000) pt212.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (490283201/500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9846861061/10000000000) := sin_encl2 _ (2835/2048) (iadd (490283201/500000000) (9846861061/10000000000) (imul_nn (9825968029/10000000000) (2456639263/2500000000) pt212.2 hd26.1 (by norm_num)) (imul_px (-20304009/10000000000) (20304009/10000000000) pt212.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (1746690387/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (980993071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (490283201/500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9846861061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (286647077/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (330280333/10000000000) := imul_nn (286647077/10000000000) (330280333/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (201149339/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1657618513/10000000000) := imul_nn (201149339/1250000000) (1657618513/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (799143557/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2303387057/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1124666073/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1258548771/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (337031/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (691645/4194304) := rpow_mid 27 (by norm_num) rp216 rp217 h1 h2
  have hx27r : (1174553863121955973/25600000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188017605695000298763/4096000000000000000) := imul_nn (1174553863121955973/25600000000000000) (188017605695000298763/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1990939/1048576) (2013925/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (3911/2048) (11493/1048576) (by norm_num) hx27
  have hc27r : (-3427603701/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1610329463/5000000000) := cos_encl2 _ (3911/2048) (isub (-3427603701/10000000000) (-1610329463/5000000000) (imul_py (-3324231153/10000000000) (-1662015737/5000000000) pt215.1 hd27.1 (by norm_num)) (imul_px (-25843137/2500000000) (25843137/2500000000) pt215.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (9394301571/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (236693477/250000000) := sin_encl2 _ (3911/2048) (iadd (9394301571/10000000000) (236693477/250000000) (imul_nn (9430737069/10000000000) (4715651791/5000000000) pt215.2 hd27.1 (by norm_num)) (imul_nx (-18217749/5000000000) (18217749/5000000000) pt215.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-3427603701/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1610329463/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (9394301571/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (236693477/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-565215341/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-517588567/10000000000) := imul_px (-565215341/10000000000) (-517588567/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1509747911/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (780619907/5000000000) := imul_nn (1509747911/10000000000) (780619907/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (2631358887/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (4089185547/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (82325437/312500000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1019584339/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2642403/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (678025/4194304) := rpow_mid 28 (by norm_num) rp219 rp220 h1 h2
  have hx28r : (4750057529253404779/102400000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23761533836502025611/512000000000000000) := imul_nn (4750057529253404779/102400000000000000) (23761533836502025611/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1260901/524288) (1272475/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (1237/512) (5787/524288) (by norm_num) hx28
  have hc28r : (-3777204947/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3703733681/5000000000) := cos_encl2 _ (1237/512) (isub (-3777204947/5000000000) (-3703733681/5000000000) (imul_py (-7481166493/10000000000) (-7480710763/10000000000) pt218.1 hd28.1 (by norm_num)) (imul_px (-73243401/10000000000) (73243401/10000000000) pt218.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (1310538467/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3359124099/5000000000) := sin_encl2 _ (1237/512) (iadd (1310538467/2000000000) (3359124099/5000000000) (imul_nn (3317634077/5000000000) (6635672379/10000000000) pt218.2 hd28.1 (by norm_num)) (imul_nx (-82575819/10000000000) (82575819/10000000000) pt218.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-3777204947/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3703733681/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (1310538467/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (3359124099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1221198743/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1166672347/10000000000) := imul_px (-1221198743/10000000000) (-1166672347/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (206409143/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (1086030063/10000000000) := imul_nn (206409143/2000000000) (1086030063/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (88135009/625000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (7306283/25000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3666459699/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5164367419/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1295733/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1330275/8388608) := rpow_mid 29 (by norm_num) rp222 rp223 h1 h2
  have hx29r : (1200020051411092541/25600000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1536753001706318253/32768000000000000) := imul_nn (1200020051411092541/25600000000000000) (1536753001706318253/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3034035/1048576) (3057741/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (5949/2048) (11853/1048576) (by norm_num) hx29
  have hc29r : (-97474379/100000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2423444709/2500000000) := cos_encl2 _ (5949/2048) (isub (-97474379/100000000) (-2423444709/2500000000) (imul_py (-9720918899/10000000000) (-9720297837/10000000000) pt221.1 hd29.1 (by norm_num)) (imul_px (-26519001/10000000000) (26519001/10000000000) pt221.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (447194003/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (98235541/400000000) := sin_encl2 _ (5949/2048) (iadd (447194003/2000000000) (98235541/400000000) (imul_nn (2345854327/10000000000) (2346004213/10000000000) pt221.2 hd29.1 (by norm_num)) (imul_nx (-13735539/1250000000) (13735539/1250000000) pt221.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-97474379/100000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2423444709/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (447194003/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (98235541/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-96609987/625000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-748667069/5000000000) := imul_px (-96609987/625000000) (-748667069/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (172687777/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (389457597/10000000000) := imul_nn (172687777/5000000000) (389457597/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-4237489/312500000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (712589531/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4011835253/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (694228127/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-645784263/10000000000) (61443591/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (436315243/78125000) (38675421837/5000000000) hT hI29 (by norm_num)
  have e3 := icmul (-2801689623/625000000) (-21711345001/5000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (10375532873/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (33989597263/10000000000) := iadd (10375532873/10000000000) (33989597263/10000000000) (iadd (55202566841/10000000000) (15482457453/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-944281387/5000000000) (19849167469/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2516576961/10000000000) (-893260193/5000000000) hM hI29 (by norm_num)
  have f3 := icmul (5007945533/5000000000) (11294270313/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-11396312701/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (3087463341/2500000000) := isub (-11396312701/10000000000) (3087463341/2500000000) (isub (-25510597/2500000000) (2236574443/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (83347701/1250000000) (350211203/5000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (480793801/1000000000) (5424166879/10000000000) hT hi29 (by norm_num)
  have hY := iadd (2737359809/5000000000) (1224917857/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2691069301/1250000000) (-10422118231/5000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-88236487/5000000000) (-153800051/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-21374754357/10000000000) (-645867609/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-971131635011/5000000000) (-388069887161/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2610168457/2000000000) (3808298111/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (290535144987/10000000000) (75056811707/2500000000) hw hr29 (by norm_num)
  have g2 := imul_nn (112686047/2500000000) (593268253/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (11639435567/400000000) (300820515081/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2354685639/10000000000) (-61067099/312500000) hwi hr29 (by norm_num)
  have g4 := imul_py (-75642918589/10000000000) (-33507463067/5000000000) hw hi29 (by norm_num)
  have hZI := isub (12932048099/2000000000) (73688771421/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4074702289/5000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (16058332111/5000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-876625669/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (23248979887/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4074702289/5000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (35/64) (71/128) (57047/4096) (1330275/8388608) (4074702289/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp225 rp226 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt224.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt224.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt224.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt224.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-208321977/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3320318053/5000000000) := imul_px (-208321977/312500000) (-3320318053/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-793204127/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-154978377/1000000000) := imul_px (-793204127/5000000000) (-154978377/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (104178023/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1679681947/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-793204127/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-154978377/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp228 rp229 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt227.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt227.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt227.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt227.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1262946461/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1002815147/2000000000) := imul_px (-1262946461/2500000000) (-1002815147/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (265518039/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2171045439/10000000000) := imul_nn (265518039/1250000000) (2171045439/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-429522277/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1654711841/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (268868029/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (621261669/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp231 rp232 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt230.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt230.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt230.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt230.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (104018197/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4203376017/10000000000) := imul_nn (104018197/250000000) (4203376017/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (411778217/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2110231009/10000000000) := imul_nn (411778217/2000000000) (2110231009/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (610659693/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (159291511/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2596627143/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1365746339/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp234 rp235 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt233.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt233.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt233.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt233.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-755902173/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3737166687/10000000000) := imul_px (-755902173/2000000000) (-3737166687/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1748108357/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1696537527/10000000000) := imul_px (-1748108357/10000000000) (-1696537527/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1336872093/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1188502511/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (424259393/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1034955151/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp237 rp238 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt236.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt236.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt236.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt236.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (183410661/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (462743087/1250000000) := imul_nn (183410661/500000000) (462743087/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-666395761/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-38543657/625000000) := imul_px (-666395761/10000000000) (-38543657/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2331341127/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (502688437/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7284921/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (418256639/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp240 rp241 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt239.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt239.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt239.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt239.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1378262901/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1325999591/10000000000) := imul_px (-1378262901/10000000000) (-1325999591/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (784737821/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (159049721/500000000) := imul_nn (784737821/2500000000) (159049721/500000000) hp7 hs7 (by norm_num)
  have hS7 : (476539113/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (593721297/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3321074309/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3599251059/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp243 rp244 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt242.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt242.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt242.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt242.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-309979119/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-97261423/400000000) := imul_px (-309979119/1250000000) (-97261423/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-1034042327/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1008716377/5000000000) := imul_px (-1034042327/5000000000) (-1008716377/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-763377363/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1244092981/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (250597931/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (316363661/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp246 rp247 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt245.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt245.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt245.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt245.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2046789291/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2096985729/10000000000) := imul_nn (2046789291/10000000000) (2096985729/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1093282693/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-534235023/2500000000) := imul_px (-1093282693/5000000000) (-534235023/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (104006913/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (213223187/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-933575731/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-555121787/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp249 rp250 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt248.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt248.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt248.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt248.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (44138919/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1127128981/5000000000) := imul_nn (44138919/200000000) (1127128981/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (427491173/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1760564507/10000000000) := imul_nn (427491173/2500000000) (1760564507/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (545396103/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (310715071/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (776388961/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7534017/62500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp252 rp253 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt251.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt251.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt251.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt251.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1113538847/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1063908197/10000000000) := imul_px (-1113538847/10000000000) (-1063908197/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (607712587/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2471388899/10000000000) := imul_nn (607712587/2500000000) (2471388899/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (403360417/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2043242513/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3207239309/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3676831619/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp255 rp256 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt254.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1283060859/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2538752259/10000000000) := imul_px (-1283060859/5000000000) (-2538752259/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-173000329/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-129207763/10000000000) := imul_px (-173000329/10000000000) (-129207763/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-19053601/200000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-247754873/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (151711949/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (221726491/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp258 rp259 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt257.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt257.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt257.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt257.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-969074783/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-230253247/2500000000) := imul_px (-969074783/10000000000) (-230253247/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-569161867/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2237804793/10000000000) := imul_px (-569161867/2500000000) (-2237804793/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1921754833/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-708261367/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (94698939/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1309819063/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp261 rp262 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt260.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt260.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt260.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt260.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1371355369/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (283796009/2000000000) := imul_nn (1371355369/10000000000) (283796009/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1912529607/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1868475033/10000000000) := imul_px (-1912529607/10000000000) (-1868475033/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-68799933/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2457311/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-230987619/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-55865597/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp264 rp265 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt263.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt263.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt263.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt263.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (281103867/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2273940607/10000000000) := imul_nn (281103867/1250000000) (2273940607/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (7752217/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (80737873/10000000000) := imul_nn (7752217/2000000000) (80737873/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (106151967/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1138198959/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-111617701/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-477918097/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp267 rp268 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt266.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt266.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt266.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt266.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (322612257/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (167106107/1250000000) := imul_nn (322612257/2500000000) (167106107/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (344523693/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (8828859/50000000) := imul_nn (344523693/2000000000) (8828859/50000000) hp16 hs16 (by norm_num)
  have hS16 : (5977761/20000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1806623387/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (121288291/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1287853703/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp270 rp271 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt269.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt269.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt269.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt269.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-440254499/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-79184847/2000000000) := imul_px (-440254499/10000000000) (-79184847/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2054726863/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2085748943/10000000000) := imul_nn (2054726863/10000000000) (2085748943/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2548626001/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3217322539/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1330584159/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1686801323/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp273 rp274 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt272.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt272.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt272.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt272.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1737431957/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1696446193/10000000000) := imul_px (-1737431957/10000000000) (-1696446193/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (545729459/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (568624943/5000000000) := imul_nn (545729459/5000000000) (568624943/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (202798511/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (760438173/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (938156809/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1127713133/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp276 rp277 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt275.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt275.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt275.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt275.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1970378723/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-970449109/5000000000) := imul_px (-1970378723/10000000000) (-970449109/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-186312551/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-165103221/5000000000) := imul_px (-186312551/5000000000) (-165103221/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1159184679/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-26251367/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1690001067/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (418064609/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp279 rp280 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt278.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt278.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt278.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt278.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-246990431/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-595336181/5000000000) := imul_px (-246990431/2000000000) (-595336181/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-762342991/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1482796329/10000000000) := imul_px (-762342991/5000000000) (-1482796329/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1197068417/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-805347117/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (231914519/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2697849761/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp282 rp283 h1 h2
  have hx21r : (173680871504754373607/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (173680871504754373607/4096000000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1232925/262144) (1238243/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9653/2048) (2659/262144) (by norm_num) hx21
  have hc21r : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (111332009/10000000000) := cos_encl2 _ (9653/2048) (isub (-22883501/2500000000) (111332009/10000000000) (imul_nn (9898747/10000000000) (4949629/5000000000) pt281.1 hd21.1 (by norm_num)) (imul_nx (-101432751/10000000000) (101432751/10000000000) pt281.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999690129/5000000000) := sin_encl2 _ (9653/2048) (iadd (-1250011939/1250000000) (-4999690129/5000000000) (imul_py (-9999995101/10000000000) (-9999480669/10000000000) pt281.2 hd21.1 (by norm_num)) (imul_px (-100411/10000000000) (100411/10000000000) pt281.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (111332009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4999690129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-541183/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (21063557/10000000000) := imul_px (-541183/312500000) (21063557/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-378395357/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-467368157/2500000000) := imul_px (-378395357/2000000000) (-467368157/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-241145469/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1589630677/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-36660633/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (828377133/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (142818381/2000000000) (1092690407/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-127708067/2500000000) (461706997/400000000) hT hI21 (by norm_num)
  have e3 := icmul (-11364843/312500000) (442334697/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-160415339/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (13077700029/10000000000) := iadd (-160415339/10000000000) (13077700029/10000000000) (iadd (203259637/10000000000) (3158841333/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16800703733/5000000000) (-2213956573/1000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-375358389/10000000000) (332237/200000000) hM hI21 (by norm_num)
  have f3 := icmul (-7946302497/2000000000) (-9814731297/2500000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (352556617/625000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (2245913143/1250000000) := isub (352556617/625000000) (2245913143/1250000000) (isub (-8404504829/2500000000) (-21764207341/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-381777/400000000) (3923577/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-6590739931/2500000000) (-26037061769/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-26372504149/10000000000) (-5205842923/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-241308427/10000000000) (73375333/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (839802157/10000000000) (857301981/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-137326301/1250000000) (-21852033/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1944082148077/10000000000) (-77688260293/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (6528511047/5000000000) (14151802063/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-2047464257/5000000000) (336673347/1000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-2677488097/10000000000) (-122048727/500000000) hwi hi21 (by norm_num)
  have hZ := iadd (-6772416611/10000000000) (92575893/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1531743/625000000) (29808729/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (354580264/9765625) (36781582923/1000000000) hw hi21 (by norm_num)
  have hZI := isub (-183920168559/5000000000) (-363060381607/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6413658649/5000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (26267625751/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2227186203/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (4268973637/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6413658649/5000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2227186203/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (35/64) (141/256) (28537/2048) (793545/4194304) (6413658649/5000000000) (2227186203/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp284 rp285 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt224.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt224.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt224.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt224.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-132965561/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1655670077/2500000000) := imul_px (-132965561/200000000) (-1655670077/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1582118717/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1545593267/10000000000) := imul_px (-1582118717/10000000000) (-1545593267/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (67034439/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (844329923/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1582118717/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1545593267/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp286 rp287 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt227.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt227.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt227.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt227.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1006030489/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-998520903/2000000000) := imul_px (-1006030489/2000000000) (-998520903/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (528762081/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (270218539/1250000000) := imul_nn (528762081/2500000000) (270218539/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-335686099/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1615284823/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (532929607/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (123231009/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp288 rp289 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt230.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt230.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt230.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt230.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (827651587/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2090337687/5000000000) := imul_nn (827651587/2000000000) (2090337687/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (511943019/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (41976691/200000000) := imul_nn (511943019/2500000000) (41976691/200000000) hp4 hs4 (by norm_num)
  have hS4 : (30747843/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2565390551/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2580701683/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (542997919/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp290 rp291 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt233.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt233.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt233.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt233.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-938956089/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1856872693/5000000000) := imul_px (-938956089/2500000000) (-1856872693/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-108572051/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-168590511/1000000000) := imul_px (-108572051/625000000) (-168590511/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-323999229/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-229670967/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (843548867/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (205816897/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp292 rp293 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt236.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt236.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt236.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt236.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (182131451/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3676124869/10000000000) := imul_nn (182131451/500000000) (3676124869/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-661747873/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-612397307/10000000000) := imul_px (-661747873/10000000000) (-612397307/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (293329013/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1263885017/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (90900497/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (208343589/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp294 rp295 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt239.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt239.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt239.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt239.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-85489133/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-328989647/2500000000) := imul_px (-85489133/625000000) (-328989647/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3115181881/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3156906623/10000000000) := imul_nn (3115181881/10000000000) (3156906623/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (122350747/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (605905723/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26375863/80000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3573593801/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp296 rp297 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt242.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt242.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt242.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt242.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2459771683/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-602966121/2500000000) := imul_px (-2459771683/10000000000) (-602966121/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2051354333/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2001111749/10000000000) := imul_px (-2051354333/10000000000) (-2001111749/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1480965707/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-600026519/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (622814271/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (393120513/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp298 rp299 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt245.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt245.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt245.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt245.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2029296943/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2079064607/10000000000) := imul_nn (2029296943/10000000000) (2079064607/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-135492419/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1059338647/5000000000) := imul_px (-135492419/625000000) (-1059338647/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (137082809/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (879011569/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-461125081/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-273097621/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp300 rp301 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt248.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt248.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt248.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt248.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2187184737/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2234073061/10000000000) := imul_nn (2187184737/10000000000) (2234073061/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (847326749/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (872400099/5000000000) := imul_nn (847326749/5000000000) (872400099/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2735515973/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (311308463/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (96550417/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (299651239/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp302 rp303 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt251.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt251.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt251.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt251.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-220631453/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1053989327/10000000000) := imul_px (-220631453/2000000000) (-1053989327/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2408187407/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2448348007/10000000000) := imul_nn (2408187407/10000000000) (2448348007/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (408089677/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2059095303/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3180590743/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3646952963/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp304 rp305 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt254.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1270667053/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1257114137/5000000000) := imul_px (-1270667053/5000000000) (-1257114137/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-85664611/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-63979817/5000000000) := imul_px (-85664611/5000000000) (-63979817/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-454487699/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-455132971/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3009261521/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3518993329/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp306 rp307 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt257.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt257.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt257.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt257.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-9594137/100000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-911831247/10000000000) := imul_px (-9594137/100000000) (-911831247/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2253950683/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1107747861/5000000000) := imul_px (-2253950683/10000000000) (-1107747861/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-934194549/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-683482109/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (377655419/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1303497607/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp308 rp309 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt260.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt260.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt260.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt260.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (271458223/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1404427291/10000000000) := imul_nn (271458223/2000000000) (1404427291/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-946457557/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-462328113/2500000000) := imul_px (-946457557/5000000000) (-462328113/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-511097983/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (37463073/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-284401069/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-109162969/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp310 rp311 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt263.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt263.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt263.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt263.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (556291979/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2250012489/10000000000) := imul_nn (556291979/2500000000) (2250012489/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (38353227/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2496509/312500000) := imul_nn (38353227/10000000000) (2496509/312500000) hp15 hs15 (by norm_num)
  have hS15 : (1714069933/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1143737781/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1099251049/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-465926557/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp312 rp313 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt266.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt266.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt266.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt266.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (638274023/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (264489713/2000000000) := imul_nn (638274023/5000000000) (264489713/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1704062067/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1746751231/10000000000) := imul_nn (1704062067/10000000000) (1746751231/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2990617979/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3609924127/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (302405509/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (640412337/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp314 rp315 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt269.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt269.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt269.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt269.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-435408887/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-24472911/625000000) := imul_px (-435408887/10000000000) (-24472911/625000000) hp17 hc17 (by norm_num)
  have hi17 : (2032111929/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1031396191/5000000000) := imul_nn (2032111929/10000000000) (1031396191/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (638802273/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3218357551/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2636922947/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (104488033/312500000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp316 rp317 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt272.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt272.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt272.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt272.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1717925801/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-104837501/625000000) := imul_px (-1717925801/10000000000) (-104837501/625000000) hp18 hc18 (by norm_num)
  have hi18 : (269801249/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1124481977/10000000000) := imul_nn (269801249/2500000000) (1124481977/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (837283291/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (308191507/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3716127943/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4468099033/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp318 rp319 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt275.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt275.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt275.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt275.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-973923061/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-959351223/5000000000) := imul_px (-973923061/5000000000) (-959351223/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-92090971/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-326430259/10000000000) := imul_px (-92090971/2500000000) (-326430259/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1110562831/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-377744911/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3347764059/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2070834387/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp320 rp321 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt278.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt278.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt278.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt278.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-610292361/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1176820339/10000000000) := imul_px (-610292361/5000000000) (-1176820339/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1506947787/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1465545799/10000000000) := imul_px (-1506947787/10000000000) (-1465545799/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2331147553/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-6218261/40000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (115051017/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (107044919/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp322 rp323 h1 h2
  have hx21r : (173680871504754373607/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (173680871504754373607/4096000000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1232925/262144) (1238243/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9653/2048) (2659/262144) (by norm_num) hx21
  have hc21r : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (111332009/10000000000) := cos_encl2 _ (9653/2048) (isub (-22883501/2500000000) (111332009/10000000000) (imul_nn (9898747/10000000000) (4949629/5000000000) pt281.1 hd21.1 (by norm_num)) (imul_nx (-101432751/10000000000) (101432751/10000000000) pt281.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999690129/5000000000) := sin_encl2 _ (9653/2048) (iadd (-1250011939/1250000000) (-4999690129/5000000000) (imul_py (-9999995101/10000000000) (-9999480669/10000000000) pt281.2 hd21.1 (by norm_num)) (imul_px (-100411/10000000000) (100411/10000000000) pt281.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (111332009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4999690129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-106957/62500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (10407269/5000000000) := imul_px (-106957/62500000) (10407269/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-467402333/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1847371403/10000000000) := imul_px (-467402333/2500000000) (-1847371403/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2348260673/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-191718839/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-1439653/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (207187893/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (682998363/10000000000) (42195309/400000000) hM hS21 (by norm_num)
  have e2 := imul_px (-20060243/500000000) (2886973097/2500000000) hT hI21 (by norm_num)
  have e3 := icmul (-2246097/62500000) (218552649/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-77582017/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (13039880411/10000000000) := iadd (-77582017/10000000000) (13039880411/10000000000) (iadd (281793503/10000000000) (12602775113/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-32720856849/10000000000) (-21361298063/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-186145373/5000000000) (12934383/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-9815448993/2500000000) (-38794799463/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (6061008231/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (3654557731/2000000000) := isub (6061008231/10000000000) (3654557731/2000000000) (isub (-31966593/9765625) (-20989007317/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-9350281/10000000000) (1537507/2000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-26051289799/10000000000) (-12864623587/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-325758001/125000000) (-25721559639/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-119227809/5000000000) (7250787/250000000) hT hr21 (by norm_num)
  have v2 := imul_nx (822657577/10000000000) (52491473/625000000) hM hi21 (by norm_num)
  have hYI := isub (-539159593/5000000000) (-532626097/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1944078180791/10000000000) (-1942202540039/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (14145107269/10000000000) (7620201111/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-4046508917/10000000000) (20793277/62500000) hw hr21 (by norm_num)
  have g2 := imul_px (-1424679911/5000000000) (-1306563333/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-6895868739/10000000000) (356898827/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6520271/2500000000) (15861097/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (35879694313/1000000000) (72693334179/2000000000) hw hi21 (by norm_num)
  have hZI := isub (-363492751979/10000000000) (-44845652617/1250000000) g3 g4 (by norm_num)
  have hPR2 : (12755833243/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (13036516491/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4884889723/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (17388276737/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12755833243/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4884889723/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (141/256) (71/128) (28537/2048) (1568327/8388608) (12755833243/10000000000) (4884889723/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp324 rp325 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-829725003/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1318893399/2000000000) := imul_px (-829725003/1250000000) (-1318893399/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1545617549/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1504896109/10000000000) := imul_px (-1545617549/10000000000) (-1504896109/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (420274997/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (681106601/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1545617549/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1504896109/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp326 rp327 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt143.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4992806923/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4934353797/10000000000) := imul_px (-4992806923/10000000000) (-4934353797/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2133697287/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2188586853/10000000000) := imul_nn (2133697287/10000000000) (2188586853/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1630606947/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-191102599/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (294039869/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (85461343/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp328 rp329 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (205591407/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4175778203/10000000000) := imul_nn (205591407/500000000) (4175778203/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (994901523/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2050725997/10000000000) := imul_nn (994901523/5000000000) (2050725997/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2481221193/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2646957411/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (80558837/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2734416741/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp330 rp331 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3750039637/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1842791469/5000000000) := imul_px (-3750039637/10000000000) (-1842791469/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1685955129/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1625467199/10000000000) := imul_px (-1685955129/10000000000) (-1625467199/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-317204611/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1038625527/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (178385531/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (554474771/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp332 rp333 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3584218177/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3642995671/10000000000) := imul_nn (3584218177/10000000000) (3642995671/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-43714853/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-646358171/10000000000) := imul_px (-43714853/625000000) (-646358171/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2315399733/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (81386567/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (192490007/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (462591371/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp334 rp335 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-263479521/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1257235569/10000000000) := imul_px (-263479521/2000000000) (-1257235569/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3085078029/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3149284561/10000000000) := imul_nn (3085078029/10000000000) (3149284561/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (62375133/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (53885383/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (819392009/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (902968983/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp336 rp337 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-246693291/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2400215707/10000000000) := imul_px (-246693291/1000000000) (-2400215707/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1000753839/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-387189701/2000000000) := imul_px (-1000753839/5000000000) (-387189701/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-734465391/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-263270283/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (638030179/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1675927427/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp338 rp339 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (490988007/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1014841597/5000000000) := imul_nn (490988007/2500000000) (1014841597/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1089257249/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-264050421/1250000000) := imul_px (-1089257249/5000000000) (-264050421/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (247510623/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (488301031/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-45122707/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-436475941/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp340 rp341 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2174509739/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1120115523/5000000000) := imul_nn (2174509739/10000000000) (1120115523/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1630322923/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (847364983/5000000000) := imul_nn (1630322923/10000000000) (847364983/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (533906197/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (804208277/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (727868783/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (50330161/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp342 rp343 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt167.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt167.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt167.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt167.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1054050209/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-995818067/10000000000) := imul_px (-1054050209/10000000000) (-995818067/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1190208189/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2442242439/10000000000) := imul_nn (1190208189/5000000000) (2442242439/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (201935097/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2221015041/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3108285161/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (231281029/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp344 rp345 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt170.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt170.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt170.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt170.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2518528699/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2468241113/10000000000) := imul_px (-2518528699/10000000000) (-2468241113/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-64667253/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-42760767/5000000000) := imul_px (-64667253/5000000000) (-42760767/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-903047923/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-30903259/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (595790131/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (361497493/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp346 rp347 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-123451563/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-58184203/625000000) := imul_px (-123451563/1250000000) (-58184203/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-1107794739/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-13470613/62500000) := imul_px (-1107794739/5000000000) (-13470613/62500000) hp13 hs13 (by norm_num)
  have hS13 : (-1890660427/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-29454333/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (763361177/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (29193537/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp348 rp349 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt176.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt176.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt176.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt176.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (259548691/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (679257533/5000000000) := imul_nn (259548691/2000000000) (679257533/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-948318211/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-917183791/5000000000) := imul_px (-948318211/5000000000) (-917183791/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-148229243/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (90170873/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-226655049/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-93672683/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp350 rp351 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt179.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt179.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt179.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt179.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1089817331/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (278332877/1250000000) := imul_nn (1089817331/5000000000) (278332877/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-69483/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (9608113/2500000000) := imul_px (-69483/500000000) (9608113/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (158671769/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1203502381/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-226932981/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-8406457/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp352 rp353 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt182.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (640047271/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1339855387/10000000000) := imul_nn (640047271/5000000000) (1339855387/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1643308713/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1704155111/10000000000) := imul_nn (1643308713/10000000000) (1704155111/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (358351529/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3746860149/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15895119/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1367896831/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp354 rp355 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt185.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt185.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt185.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt185.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-195804857/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-172578869/5000000000) := imul_px (-195804857/5000000000) (-172578869/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1995329641/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (51178327/250000000) := imul_nn (1995329641/10000000000) (51178327/250000000) hp17 hs17 (by norm_num)
  have hS17 : (1237601259/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3401702411/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2503973449/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3415029911/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp356 rp357 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt188.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt188.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt188.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt188.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1677767659/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1618963379/10000000000) := imul_px (-1677767659/10000000000) (-1618963379/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (108655589/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (285895133/2500000000) := imul_nn (108655589/1000000000) (285895133/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (797434859/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (222842379/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3590529339/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4558610443/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp358 rp359 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt191.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt191.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt191.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt191.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-60361171/312500000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-940841979/5000000000) := imul_px (-60361171/312500000) (-940841979/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-81617913/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-282329893/10000000000) := imul_px (-81617913/2500000000) (-282329893/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1134122613/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-49472463/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3264057687/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (85525611/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp360 rp361 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170897539009485638689/4096000000000000000) := imul_nn (8540832711899742699/204800000000000000) (170897539009485638689/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4219629/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8221/2048) (10477/1048576) (by norm_num) hx20
  have hc20r : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6351764969/10000000000) := cos_encl2 _ (8221/2048) (isub (-1301030857/2000000000) (-6351764969/10000000000) (imul_py (-257144803/400000000) (-6428299179/10000000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-7653421/1000000000) (7653421/1000000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595205251/10000000000) := sin_encl2 _ (8221/2048) (iadd (-3862026297/5000000000) (-7595205251/10000000000) (imul_py (-7659820099/10000000000) (-3829718873/5000000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-12846499/2000000000) (12846499/2000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6351764969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595205251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1234789333/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1177781593/10000000000) := imul_px (-1234789333/10000000000) (-1177781593/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-18326963/125000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-704173799/5000000000) := imul_px (-18326963/125000000) (-704173799/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1184455973/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1276726519/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1797900647/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (358491619/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp362 rp363 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1085505446905370519/25600000000000000) := imul_nn (8679933469946793331/204800000000000000) (1085505446905370519/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (613845/131072) (616491/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2403/512) (1323/131072) (by norm_num) hx21
  have hc21r : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89356259/10000000000) := cos_encl2 _ (2403/512) (isub (-18200199/625000000) (-89356259/10000000000) (imul_py (-190284569/10000000000) (-95137437/5000000000) pt197.1 hd21.1 (by norm_num)) (imul_nx (-20183723/2000000000) (20183723/2000000000) pt197.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999575943/1000000000) := sin_encl2 _ (2403/512) (iadd (-100001101/100000000) (-999575943/1000000000) (imul_py (-4999094713/5000000000) (-1249710013/1250000000) pt197.2 hd21.1 (by norm_num)) (imul_nx (-960337/5000000000) (960337/5000000000) pt197.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-89356259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-999575943/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-10759893/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-8060209/5000000000) := imul_px (-10759893/2000000000) (-8060209/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-923754611/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1803296507/10000000000) := imul_px (-923754611/5000000000) (-1803296507/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2422711411/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1292846937/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-1984343/400000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (212927289/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp364 rp365 h1 h2
  have hx22r : (8812562034521870423/204800000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176334698836783024011/4096000000000000000) := imul_nn (8812562034521870423/204800000000000000) (176334698836783024011/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5589929/1048576) (5611607/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10939/2048) (10839/1048576) (by norm_num) hx22
  have hc22r : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5966304869/10000000000) := cos_encl2 _ (10939/2048) (isub (5798809487/10000000000) (5966304869/10000000000) (imul_nn (2941200017/5000000000) (2941357161/5000000000) pt200.1 hd22.1 (by norm_num)) (imul_nx (-83590547/10000000000) (83590547/10000000000) pt200.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4012697243/5000000000) := sin_encl2 _ (10939/2048) (iadd (-1018430537/1250000000) (-4012697243/5000000000) (imul_py (-505414713/625000000) (-4043101687/5000000000) pt200.2 hd22.1 (by norm_num)) (imul_px (-7601111/1250000000) (7601111/1250000000) pt200.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5966304869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4012697243/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1019120819/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (268547297/2500000000) := imul_nn (1019120819/10000000000) (268547297/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-733443627/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-705217737/5000000000) := imul_px (-733443627/5000000000) (-705217737/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-21931103/156250000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-218657749/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1516495829/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-345799029/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp366 rp367 h1 h2
  have hx23r : (4469647004805657653/102400000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178870538536161391209/4096000000000000000) := imul_nn (4469647004805657653/102400000000000000) (178870538536161391209/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6238461/1048576) (6260483/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6103/1024) (11011/1048576) (by norm_num) hx23
  have hc23r : (9448285697/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9515515639/10000000000) := cos_encl2 _ (6103/1024) (isub (9448285697/10000000000) (9515515639/10000000000) (imul_nn (948163927/1000000000) (4741081033/5000000000) pt203.1 hd23.1 (by norm_num)) (imul_nx (-33353573/10000000000) (33353573/10000000000) pt203.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-818956843/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3076509627/10000000000) := sin_encl2 _ (6103/1024) (iadd (-818956843/2500000000) (-3076509627/10000000000) (imul_py (-3176256061/10000000000) (-1588040469/5000000000) pt203.2 hd23.1 (by norm_num)) (imul_px (-99571311/10000000000) (99571311/10000000000) pt203.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9448285697/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9515515639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-818956843/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3076509627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (809749671/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (835736463/5000000000) := imul_nn (809749671/5000000000) (835736463/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-575424073/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-6591679/125000000) := imul_px (-575424073/10000000000) (-6591679/125000000) hp23 hs23 (by norm_num)
  have hS23 : (172727/8000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1452815177/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1045959951/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-873133349/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (701925/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2878289/16777216) := rpow_mid 24 (by norm_num) rp368 rp369 h1 h2
  have hx24r : (9060631470319299851/204800000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181298436859910446621/4096000000000000000) := imul_nn (9060631470319299851/204800000000000000) (181298436859910446621/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (271619/1048576) (293629/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (69/256) (11005/1048576) (by norm_num) hx24
  have hc24r : (9610480803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666904753/10000000000) := cos_encl2 _ (69/256) (isub (9610480803/10000000000) (9666904753/10000000000) (imul_nn (9638427347/10000000000) (9638958209/10000000000) pt206.1 hd24.1 (by norm_num)) (imul_px (-1746659/625000000) (1746659/625000000) pt206.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1280743543/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (172747441/625000000) := sin_encl2 _ (69/256) (iadd (1280743543/5000000000) (172747441/625000000) (imul_nn (166415609/625000000) (1331398199/5000000000) pt206.2 hd24.1 (by norm_num)) (imul_px (-50581329/5000000000) (50581329/5000000000) pt206.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9610480803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9666904753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1280743543/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (172747441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1608332809/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (414612079/2500000000) := imul_nn (1608332809/10000000000) (414612079/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (428669887/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (23709157/500000000) := imul_nn (428669887/10000000000) (23709157/500000000) hp24 hs24 (by norm_num)
  have hS24 : (1824241559/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3111263493/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-332650003/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-398950209/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2743963/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2813847/16777216) := rpow_mid 25 (by norm_num) rp370 rp371 h1 h2
  have hx25r : (1147126872087068357/25600000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (183627209181307490653/4096000000000000000) := imul_nn (1147126872087068357/25600000000000000) (183627209181307490653/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (433695/524288) (444897/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (429/512) (5601/524288) (by norm_num) hx25
  have hc25r : (3305269427/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6769720797/10000000000) := cos_encl2 _ (429/512) (isub (3305269427/5000000000) (6769720797/10000000000) (imul_nn (6689938937/10000000000) (3345160357/5000000000) pt209.1 hd25.1 (by norm_num)) (imul_px (-79400083/10000000000) (79400083/10000000000) pt209.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1472087627/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3751904223/5000000000) := sin_encl2 _ (429/512) (iadd (1472087627/2000000000) (3751904223/5000000000) (imul_nn (7431911231/10000000000) (148646707/200000000) pt209.2 hd25.1 (by norm_num)) (imul_px (-8934137/1250000000) (8934137/1250000000) pt209.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (3305269427/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (6769720797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1472087627/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (3751904223/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1081173063/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1135406409/10000000000) := imul_nn (1081173063/10000000000) (1135406409/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (240764259/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (629263189/5000000000) := imul_nn (240764259/2000000000) (629263189/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (1452707311/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2123334951/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-5742859/125000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (859576169/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2684089/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (688323/4194304) := rpow_mid 26 (by norm_num) rp372 rp373 h1 h2
  have hx26r : (9288833229896550987/204800000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (185864633204562768907/4096000000000000000) := imul_nn (9288833229896550987/204800000000000000) (185864633204562768907/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1440039/1048576) (1463001/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2835/2048) (11481/1048576) (by norm_num) hx26
  have hc26r : (1746690387/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (980993071/5000000000) := cos_encl2 _ (2835/2048) (isub (1746690387/10000000000) (980993071/5000000000) (imul_nn (927141343/5000000000) (1854393843/10000000000) pt212.1 hd26.1 (by norm_num)) (imul_px (-107592299/10000000000) (107592299/10000000000) pt212.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (490283201/500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9846861061/10000000000) := sin_encl2 _ (2835/2048) (iadd (490283201/500000000) (9846861061/10000000000) (imul_nn (9825968029/10000000000) (2456639263/2500000000) pt212.2 hd26.1 (by norm_num)) (imul_px (-20304009/10000000000) (20304009/10000000000) pt212.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (1746690387/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (980993071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (490283201/500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9846861061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (139721407/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (20123723/625000000) := imul_nn (139721407/5000000000) (20123723/625000000) hp26 hc26 (by norm_num)
  have hi26 : (1568751033/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (40398961/250000000) := imul_nn (1568751033/10000000000) (40398961/250000000) hp26 hs26 (by norm_num)
  have hS26 : (796214359/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (456864947/1000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1109322313/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2475534609/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1017238359/5000000000) (-174171891/1250000000) hM hS26 (by norm_num)
  have e2 := imul_nn (15442763253/10000000000) (8619496023/2500000000) hT hI26 (by norm_num)
  have e3 := icmul (1816378291/2500000000) (261608399/312500000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (20673799699/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (10364019433/2500000000) := iadd (20673799699/10000000000) (10364019433/2500000000) (iadd (2681657307/2000000000) (8271152241/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5542009613/1250000000) (31814910439/5000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-551193253/5000000000) (-485328511/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (20393763429/5000000000) (525186493/125000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (112259439/400000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (11972340263/5000000000) := isub (112259439/400000000) (11972340263/5000000000) (isub (8964281083/2000000000) (8091525923/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-143381527/10000000000) (-122256231/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (5459605951/2500000000) (22506245393/10000000000) hT hi26 (by norm_num)
  have hY := iadd (21695042277/10000000000) (11191994581/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (486261879/1250000000) (4484367289/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-719606493/10000000000) (-2680971/39062500) hM hi26 (by norm_num)
  have hYI := isub (572052951/1250000000) (2601986891/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-19422547251/100000000) (-1940340890883/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7612991333/5000000000) (17409362793/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-31268316867/5000000000) (-27110715933/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (2388577603/10000000000) (112531227/400000000) hwi hi26 (by norm_num)
  have hZ := iadd (-60148056131/10000000000) (-51408151191/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (53184893/1250000000) (70068239/1250000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-156930145783/5000000000) (-152195588847/5000000000) hw hi26 (by norm_num)
  have hZI := isub (152408328419/5000000000) (157210418739/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4644511443/5000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (30443786879/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (295368887/2500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (22664227817/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4644511443/5000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (295368887/2500000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (71/128) (9/16) (57047/4096) (688323/4194304) (4644511443/5000000000) (295368887/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp374 rp375 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt224.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt224.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt224.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt224.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1657575399/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1320954527/2000000000) := imul_px (-1657575399/2500000000) (-1320954527/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-315568157/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-385353499/2500000000) := imul_px (-315568157/2000000000) (-385353499/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (842424601/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (679045473/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-315568157/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-385353499/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp376 rp377 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt227.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt227.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt227.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt227.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5008612393/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-49712247/100000000) := imul_px (-5008612393/10000000000) (-49712247/100000000) hp3 hc3 (by norm_num)
  have hi3 : (105299553/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1076245651/5000000000) := imul_nn (105299553/500000000) (1076245651/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1638913989/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-315199467/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (21126011/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (305538653/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp378 rp379 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt230.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt230.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt230.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt230.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4115908793/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4158097717/10000000000) := imul_nn (4115908793/10000000000) (4158097717/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (407342569/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1043749917/5000000000) := imul_nn (407342569/2000000000) (1043749917/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (619248701/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1291050191/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (32060789/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (134928857/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp380 rp381 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt233.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt233.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt233.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt233.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3732286141/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1845235281/5000000000) := imul_px (-3732286141/10000000000) (-1845235281/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-345253173/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-418834797/2500000000) := imul_px (-345253173/2000000000) (-418834797/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1255291337/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-55418509/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (167719451/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15988093/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp382 rp383 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt236.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt236.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt236.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt236.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (180861157/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3650485509/10000000000) := imul_nn (180861157/500000000) (3650485509/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-657132471/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-608126081/10000000000) := imul_px (-657132471/10000000000) (-608126081/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2361931803/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2542115329/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11341549/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (415111871/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp384 rp385 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt239.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt239.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt239.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt239.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-678734203/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-163249191/1250000000) := imul_px (-678734203/5000000000) (-163249191/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (772898063/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (783250319/2500000000) := imul_nn (772898063/2500000000) (783250319/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1004463397/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1236121801/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (818264259/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3548113147/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp386 rp387 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt242.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt242.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt242.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt242.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2439872181/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1196176423/5000000000) := imul_px (-2439872181/10000000000) (-1196176423/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2034758919/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-992461521/5000000000) := imul_px (-2034758919/10000000000) (-992461521/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-89713049/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-231246209/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1238298117/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (312638021/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp388 rp389 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt245.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt245.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt245.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt245.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2011954361/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (515324111/2500000000) := imul_nn (2011954361/10000000000) (515324111/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-429870303/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1050285429/5000000000) := imul_px (-429870303/2000000000) (-1050285429/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (576545577/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (905065399/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-455526699/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-537380753/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp390 rp391 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt248.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt248.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt248.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt248.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (541900067/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (221406897/1000000000) := imul_nn (541900067/2500000000) (221406897/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (104967453/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (17291771/100000000) := imul_nn (104967453/625000000) (17291771/100000000) hp10 hs10 (by norm_num)
  have hS10 : (548829169/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3119134369/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15368517/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1191796347/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp392 rp393 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt251.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt251.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt251.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt251.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-218574497/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-32630097/312500000) := imul_px (-218574497/2000000000) (-32630097/312500000) hp11 hc11 (by norm_num)
  have hi11 : (596434037/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (60638049/250000000) := imul_nn (596434037/2500000000) (60638049/250000000) hp11 hs11 (by norm_num)
  have hS11 : (20640917/125000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (414994253/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1577080999/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3617318307/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp394 rp395 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt254.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2516785209/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2489941571/10000000000) := imul_px (-2516785209/10000000000) (-2489941571/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-5302319/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-63361791/5000000000) := imul_px (-5302319/312500000) (-63361791/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-865511849/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-207485153/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (298448779/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (139623789/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp396 rp397 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt257.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt257.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt257.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt257.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-949849147/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-45137041/500000000) := imul_px (-949849147/10000000000) (-45137041/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1115740339/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-54835213/250000000) := imul_px (-1115740339/5000000000) (-54835213/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-453840249/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-658855563/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (94125889/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (259437241/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp398 rp399 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt260.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt260.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt260.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt260.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1343370937/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (695011939/5000000000) := imul_nn (1343370937/10000000000) (695011939/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1873501907/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-28599159/156250000) := imul_px (-1873501907/10000000000) (-28599159/156250000) hp14 hs14 (by norm_num)
  have hS14 : (-471990059/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (4519547/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-224098959/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-533159971/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp400 rp401 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt263.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt263.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt263.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt263.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2201753291/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (556584267/2500000000) := imul_nn (2201753291/10000000000) (556584267/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (758993/200000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (3161907/400000000) := imul_nn (758993/200000000) (3161907/400000000) hp15 hs15 (by norm_num)
  have hS15 : (54055101/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (114932491/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-216509029/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-56764037/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp402 rp403 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt266.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt266.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt266.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt266.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1262797239/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (654101449/5000000000) := imul_nn (1262797239/10000000000) (654101449/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (842853067/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (345586979/2000000000) := imul_nn (842853067/5000000000) (345586979/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2992560471/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1803426359/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (603160989/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1273822599/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp404 rp405 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt269.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt269.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt269.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt269.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-86123331/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-96814223/2500000000) := imul_px (-86123331/2000000000) (-96814223/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2009745979/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2040088709/10000000000) := imul_nn (2009745979/10000000000) (2040088709/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (320242977/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1609797913/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (326613371/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (828477827/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp406 rp407 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt272.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt272.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt272.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt272.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1698638499/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1658567969/10000000000) := imul_px (-1698638499/10000000000) (-1658567969/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1067088841/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (27796433/250000000) := imul_nn (1067088841/10000000000) (27796433/250000000) hp18 hs18 (by norm_num)
  have hS18 : (863305317/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1561027857/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3679995809/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1106442157/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp408 rp409 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt275.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt275.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt275.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt275.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1925570929/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1896760237/10000000000) := imul_px (-1925570929/10000000000) (-1896760237/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-182075673/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-64539443/2000000000) := imul_px (-182075673/5000000000) (-64539443/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-265566403/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-16786619/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3315844463/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4103071413/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp410 rp411 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt278.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt278.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt278.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt278.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-150798091/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1163129433/10000000000) := imul_px (-150798091/1250000000) (-1163129433/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-186177039/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-362123979/2500000000) := imul_px (-186177039/1250000000) (-362123979/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-113432517/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1498861813/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1826428151/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2654575497/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp412 rp413 h1 h2
  have hx21r : (173680871504754373607/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (173680871504754373607/4096000000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1232925/262144) (1238243/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9653/2048) (2659/262144) (by norm_num) hx21
  have hc21r : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (111332009/10000000000) := cos_encl2 _ (9653/2048) (isub (-22883501/2500000000) (111332009/10000000000) (imul_nn (9898747/10000000000) (4949629/5000000000) pt281.1 hd21.1 (by norm_num)) (imul_nx (-101432751/10000000000) (101432751/10000000000) pt281.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999690129/5000000000) := sin_encl2 _ (9653/2048) (iadd (-1250011939/1250000000) (-4999690129/5000000000) (imul_py (-9999995101/10000000000) (-9999480669/10000000000) pt281.2 hd21.1 (by norm_num)) (imul_px (-100411/10000000000) (100411/10000000000) pt281.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (111332009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4999690129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-8455403/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (4113693/2000000000) := imul_px (-8455403/5000000000) (4113693/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-923753263/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1825531231/10000000000) := imul_px (-923753263/5000000000) (-1825531231/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1142780573/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-369573337/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-168627/80000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (414522133/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (652527923/10000000000) (254447237/2500000000) hM hS21 (by norm_num)
  have e2 := imul_px (-293707807/10000000000) (1155197081/1000000000) hT hI21 (by norm_num)
  have e3 := icmul (-177563463/5000000000) (86387553/2000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (369319/1000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (13001697523/10000000000) := iadd (369319/1000000000) (13001697523/10000000000) (iadd (89705029/2500000000) (6284879879/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1990449781/625000000) (-20588916167/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-14767351/400000000) (293327/312500000) hM hI21 (by norm_num)
  have f3 := icmul (-19398818523/5000000000) (-38336155851/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (6479572891/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (9288952327/5000000000) := isub (6479572891/10000000000) (9288952327/5000000000) (isub (-398207287/125000000) (-2527466549/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-1831879/2000000000) (3765297/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-25743307487/10000000000) (-3178133549/1250000000) hT hi21 (by norm_num)
  have hY := iadd (-12876233441/5000000000) (-12708768899/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-235636559/10000000000) (286602679/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (402900447/5000000000) (3290871/40000000) hM hi21 (by norm_num)
  have hYI := isub (-1058354309/10000000000) (-103839643/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-194407390833/1000000000) (-971099133789/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15233192443/10000000000) (16329002381/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-799732323/2000000000) (410948209/1250000000) hw hr21 (by norm_num)
  have g2 := imul_px (-3016793847/10000000000) (-556173371/2000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-3507727731/5000000000) (506718817/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1380683/500000000) (8396563/2500000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (14182174377/400000000) (359168923267/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-359196536927/10000000000) (-354520773173/10000000000) g3 g4 (by norm_num)
  have hPR2 : (634231149/500000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (25879941753/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2656894457/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (3540050669/2000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (634231149/500000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2656894457/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (71/128) (143/256) (28537/2048) (774893/4194304) (634231149/500000000) (2656894457/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp414 rp415 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt224.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt224.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt224.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt224.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6612373323/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3293456833/5000000000) := imul_px (-6612373323/10000000000) (-3293456833/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-786787159/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1537246091/10000000000) := imul_px (-786787159/5000000000) (-1537246091/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3387626677/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1706543167/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-786787159/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1537246091/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp416 rp417 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt227.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt227.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt227.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt227.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-124679101/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-123748421/250000000) := imul_px (-124679101/250000000) (-123748421/250000000) hp3 hc3 (by norm_num)
  have hi3 : (8387891/40000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (21432737/100000000) := imul_nn (8387891/40000000) (21432737/100000000) hp3 hs3 (by norm_num)
  have hS3 : (-1599537363/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-768425253/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (16356201/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (606027609/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp418 rp419 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt230.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt230.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt230.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt230.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2046840227/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2067820721/5000000000) := imul_nn (2046840227/5000000000) (2067820721/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2025713393/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (259528257/1250000000) := imul_nn (2025713393/10000000000) (259528257/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2494143091/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (324848867/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (101964473/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (536450733/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp420 rp421 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt233.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt233.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt233.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt233.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-115902973/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-146693667/400000000) := imul_px (-115902973/312500000) (-146693667/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-857723501/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-416209879/2500000000) := imul_px (-857723501/5000000000) (-416209879/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-242950409/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1068550739/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (833664823/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1017414149/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp422 rp423 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt236.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt236.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt236.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt236.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3591994407/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1812512427/5000000000) := imul_nn (3591994407/10000000000) (1812512427/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-652549239/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-150971159/2500000000) := imul_px (-652549239/10000000000) (-150971159/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1188621181/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (511294823/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2829931/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (413529513/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp424 rp425 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt239.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt239.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt239.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt239.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1347189023/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1296104179/10000000000) := imul_px (-1347189023/10000000000) (-1296104179/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3068181849/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (310927673/1000000000) := imul_nn (3068181849/10000000000) (310927673/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1030053339/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (78773121/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3249297433/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3522806243/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp426 rp427 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt242.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt242.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt242.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt242.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-75629187/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-59324971/250000000) := imul_px (-75629187/312500000) (-59324971/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1009149013/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1968865121/10000000000) := imul_px (-1009149013/5000000000) (-1968865121/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-278016129/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-139078613/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1230999407/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (776970561/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp428 rp429 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt245.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt245.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt245.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt245.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1994759499/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2043680409/10000000000) := imul_nn (1994759499/10000000000) (2043680409/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2130982953/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2082618649/10000000000) := imul_px (-2130982953/10000000000) (-2082618649/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (302339427/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (186210301/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-449991773/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-528677527/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp430 rp431 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt248.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt248.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt248.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt248.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (107409557/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (438848759/2000000000) := imul_nn (107409557/500000000) (438848759/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1664440853/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (342738747/2000000000) := imul_nn (1664440853/10000000000) (342738747/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1376434997/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (31252953/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (764457307/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (74063513/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp432 rp433 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt251.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt251.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt251.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt251.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-108268377/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1034428339/10000000000) := imul_px (-108268377/1000000000) (-1034428339/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (73859183/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1201454559/5000000000) := imul_nn (73859183/312500000) (1201454559/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (104386639/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2090866961/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3127951163/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1793962663/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp434 rp435 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt254.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-623118459/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2465889773/10000000000) := imul_px (-623118459/2500000000) (-2465889773/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-168035207/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-25099897/2000000000) := imul_px (-168035207/10000000000) (-25099897/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-205571903/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-93755703/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (739978989/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3462425841/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp436 rp437 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt257.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt257.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt257.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt257.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-188075943/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-893741257/10000000000) := imul_px (-188075943/2000000000) (-893741257/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2209234143/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2171542091/10000000000) := imul_px (-2209234143/10000000000) (-2171542091/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1762667327/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1268764069/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (750681813/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1032707/8000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp438 rp439 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt260.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt260.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt260.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt260.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1329593437/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1375768017/10000000000) := imul_nn (1329593437/10000000000) (1375768017/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-463571893/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-905787149/5000000000) := imul_px (-463571893/2500000000) (-905787149/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-43307389/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (26750987/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1103605759/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-130172637/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp440 rp441 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt263.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt263.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt263.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt263.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1089292637/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (550727543/2500000000) := imul_nn (1089292637/5000000000) (550727543/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (37550323/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (78215887/10000000000) := imul_nn (37550323/10000000000) (78215887/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (218188923/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (57747853/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-266513859/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-442474661/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp442 rp443 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt266.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt266.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt266.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt266.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (15614931/125000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1294111129/10000000000) := imul_nn (15614931/125000000) (1294111129/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (208443479/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1709321833/10000000000) := imul_nn (208443479/1250000000) (1709321833/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (374338233/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3604025249/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (150373099/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (316711793/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp444 rp445 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt269.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt269.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt269.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt269.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-425877183/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-23937171/625000000) := imul_px (-425877183/10000000000) (-23937171/625000000) hp17 hc17 (by norm_num)
  have hi17 : (1987626679/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (504408749/2500000000) := imul_nn (1987626679/10000000000) (504408749/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2568828681/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3221030513/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (103564763/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (410560271/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp446 rp447 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt272.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt272.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt272.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt272.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1679568037/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-25624173/156250000) := imul_px (-1679568037/10000000000) (-25624173/156250000) hp18 hc18 (by norm_num)
  have hi18 : (211021707/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (549687299/5000000000) := imul_nn (211021707/2000000000) (549687299/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (222315161/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1581083441/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (364422761/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2191928383/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp448 rp449 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt275.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt275.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt275.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt275.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-380710041/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1875069247/10000000000) := imul_px (-380710041/2000000000) (-1875069247/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-359986931/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-319006911/10000000000) := imul_px (-359986931/10000000000) (-319006911/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1014289561/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-146992903/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3284240679/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (812969971/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp450 rp451 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt278.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt278.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt278.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt278.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-596174949/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1149597797/10000000000) := imul_px (-596174949/5000000000) (-1149597797/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1472088751/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1431644379/10000000000) := imul_px (-1472088751/10000000000) (-1431644379/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2206639459/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1443583603/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (226518991/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (658301369/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (315783913/5000000000) (974024449/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (630968207/250000000) (9172825277/2500000000) hT hI20 (by norm_num)
  have e3 := icmul (-596174949/250000000) (-1149597797/500000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (1011649073/5000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (14673369617/10000000000) := iadd (1011649073/5000000000) (14673369617/10000000000) (iadd (12935148053/5000000000) (37665325557/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7686873809/2500000000) (-20105496533/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-232462671/2000000000) (-198204117/2500000000) hM hI20 (by norm_num)
  have f3 := icmul (-1472088751/500000000) (-1431644379/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (-330447797/2500000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (5249295921/5000000000) := isub (-330447797/2500000000) (5249295921/5000000000) (isub (-1872167423/625000000) (-9471591589/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (125737259/2500000000) (263155349/5000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-10256102707/5000000000) (-19939213107/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-10004628189/5000000000) (-19412902409/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-16614301289/10000000000) (-16011012091/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (125268883/2000000000) (81223647/1250000000) hM hi20 (by norm_num)
  have hYI := isub (-3452818093/2000000000) (-8318678253/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-972034665347/5000000000) (-971096844971/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8160638809/5000000000) (870880127/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (22327415873/1000000000) (7243783963/312500000) hw hr20 (by norm_num)
  have g2 := imul_px (-2564025677/10000000000) (-467325307/2000000000) hwi hi20 (by norm_num)
  have hZ := iadd (220710133053/10000000000) (229464460281/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1038393831/5000000000) (-1876290479/10000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (278053067913/10000000000) (35773032411/1250000000) hw hi20 (by norm_num)
  have hZI := isub (-5765220939/200000000) (-34991169799/1250000000) g3 g4 (by norm_num)
  have hPR2 : (1581171863/1250000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (6408524931/2500000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5795799369/10000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (17964264749/10000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1581171863/1250000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5795799369/10000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (143/256) (9/16) (28537/2048) (3147553/16777216) (1581171863/1250000000) (5795799369/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp225 rp226 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-416201199/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3316905697/5000000000) := imul_px (-416201199/625000000) (-3316905697/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-322972229/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-12342003/78125000) := imul_px (-322972229/2000000000) (-12342003/78125000) hp2 hs2 (by norm_num)
  have hS2 : (208798801/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1683094303/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-322972229/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-12342003/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp228 rp229 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-506744841/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5029599807/10000000000) := imul_px (-506744841/1000000000) (-5029599807/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2086832183/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2134520077/10000000000) := imul_nn (2086832183/10000000000) (2134520077/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-863333797/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1663411201/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (235985519/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (554743693/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp231 rp232 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (828275057/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4183693981/10000000000) := imul_nn (828275057/2000000000) (4183693981/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2098166417/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (268546133/1250000000) := imul_nn (2098166417/10000000000) (268546133/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2414707691/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (126014139/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (514027491/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2703112757/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp234 rp235 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3761187787/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3718055267/10000000000) := imul_px (-3761187787/10000000000) (-3718055267/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-357780631/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1736288571/10000000000) := imul_px (-357780631/2000000000) (-1736288571/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-42077503/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1197772487/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7812343/100000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (483412093/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp237 rp238 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (45950609/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (463652441/1250000000) := imul_nn (45950609/125000000) (463652441/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-12421331/200000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-285983081/5000000000) := imul_px (-12421331/200000000) (-285983081/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (145598039/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2511447041/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (640671/40000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (49357253/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp240 rp241 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-709786803/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-683884007/5000000000) := imul_px (-709786803/5000000000) (-683884007/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (624153231/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3162984523/10000000000) := imul_nn (624153231/2000000000) (3162984523/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (454997509/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1143679027/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (656186781/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3557842547/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp243 rp244 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2451867871/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1201595241/5000000000) := imul_px (-2451867871/10000000000) (-1201595241/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-42029839/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1025393101/5000000000) := imul_px (-42029839/200000000) (-1025393101/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1541872853/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-251902291/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (235888391/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (301411269/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp246 rp247 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1038800959/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2126972951/10000000000) := imul_nn (1038800959/5000000000) (2126972951/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-67399859/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2107605587/10000000000) := imul_px (-67399859/312500000) (-2107605587/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (107145813/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (108432687/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-977353533/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-300274621/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp249 rp250 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1090178663/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2227809909/10000000000) := imul_nn (1090178663/5000000000) (2227809909/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1743673521/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (896989781/5000000000) := imul_nn (1743673521/10000000000) (896989781/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2716086391/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (619054281/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (191579997/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (14917879/125000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp252 rp253 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-143945029/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-551105899/5000000000) := imul_px (-143945029/1250000000) (-551105899/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (603350731/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (490844623/2000000000) := imul_nn (603350731/2500000000) (490844623/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1564526159/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1993059607/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (99366341/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (729530687/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp255 rp256 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-640902109/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-158471961/625000000) := imul_px (-640902109/2500000000) (-158471961/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-215617469/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-42823579/2500000000) := imul_px (-215617469/10000000000) (-42823579/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-999082277/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-542491769/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2964105443/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3476359119/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp258 rp259 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-116467617/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-883147673/10000000000) := imul_px (-116467617/1250000000) (-883147673/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-572976857/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2253291809/10000000000) := imul_px (-572976857/2500000000) (-2253291809/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1930823213/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-712819721/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (134439603/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (122306731/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp261 rp262 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (56174009/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (29040189/200000000) := imul_nn (56174009/400000000) (29040189/200000000) hp14 hc14 (by norm_num)
  have hi14 : (-471982013/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-73738083/400000000) := imul_px (-471982013/2500000000) (-73738083/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-131618247/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3296251/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1215730037/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-124076953/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp264 rp265 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (561774157/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1136443109/5000000000) := imul_nn (561774157/2500000000) (1136443109/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (19657091/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (60173171/5000000000) := imul_nn (19657091/2500000000) (60173171/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (43015591/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1149628113/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1137101673/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-500038423/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp267 rp268 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (12585321/100000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1305323143/10000000000) := imul_nn (12585321/100000000) (1305323143/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1746116083/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (894580831/5000000000) := imul_nn (1746116083/10000000000) (894580831/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (148957787/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3604579369/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (60901441/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1289123239/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp270 rp271 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-478476291/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-434375449/10000000000) := imul_px (-478476291/10000000000) (-434375449/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1023176229/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2077906393/10000000000) := imul_nn (1023176229/5000000000) (2077906393/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2500679449/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (39627549/125000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (663841717/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (26304919/78125000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp273 rp274 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1758147683/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1717539359/10000000000) := imul_px (-1758147683/10000000000) (-1717539359/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (529266789/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (138048571/1250000000) := imul_nn (529266789/5000000000) (138048571/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (371265883/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1452664561/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1856950223/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (22357091/50000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp276 rp277 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-39270537/200000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-966642311/5000000000) := imul_px (-39270537/200000000) (-966642311/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-411139401/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-73589217/2000000000) := imul_px (-411139401/10000000000) (-73589217/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-305248771/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-480620061/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (660552209/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (820694423/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp279 rp280 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171059308552257602587/4096000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (171059308552257602587/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (532645/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4151/1024) (1317/131072) (by norm_num) hx20
  have hc20r : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-604095173/1000000000) := cos_encl2 _ (4151/1024) (isub (-6200178907/10000000000) (-604095173/1000000000) (imul_py (-6120719807/10000000000) (-612041083/1000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-794591/100000000) (794591/100000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7846120893/10000000000) := sin_encl2 _ (4151/1024) (iadd (-796952101/1000000000) (-7846120893/10000000000) (imul_py (-988502569/1250000000) (-7907621351/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-30750229/5000000000) (30750229/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-604095173/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7846120893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-602384509/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1160171141/10000000000) := imul_px (-602384509/5000000000) (-1160171141/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1548573379/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1506855779/10000000000) := imul_px (-1548573379/10000000000) (-1506855779/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1212882051/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-820395601/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (877093833/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (162288521/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp282 rp283 h1 h2
  have hx21r : (86881536805286440297/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1086532973228102477/25600000000000000) := imul_nn (86881536805286440297/2048000000000000000) (1086532973228102477/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4952641/1048576) (4974015/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4847/1024) (10687/1048576) (by norm_num) hx21
  have hc21r : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155987899/5000000000) := cos_encl2 _ (4847/1024) (isub (108171521/10000000000) (155987899/5000000000) (imul_nn (210068203/10000000000) (52519779/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50948341/5000000000) (50948341/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997566361/5000000000) := sin_encl2 _ (4847/1024) (iadd (-1999986841/2000000000) (-4997566361/5000000000) (imul_py (-1999558619/2000000000) (-1249659229/1250000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-214111/1000000000) (214111/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (155987899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4997566361/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (20223623/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (59024533/10000000000) := imul_nn (20223623/10000000000) (59024533/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-945973133/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1868678513/10000000000) := imul_px (-945973133/5000000000) (-1868678513/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2405540479/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1581766669/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-688793/50000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (727937823/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp452 rp453 h1 h2
  have hx22r : (88209078491459353301/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176501615129264421513/4096000000000000000) := imul_nn (88209078491459353301/2048000000000000000) (176501615129264421513/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2816245/524288) (2827019/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5511/1024) (5387/524288) (by norm_num) hx22
  have hc22r : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143048059/5000000000) := cos_encl2 _ (5511/1024) (isub (3062312207/5000000000) (3143048059/5000000000) (imul_nn (6205196481/10000000000) (6205524051/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-80572067/10000000000) (80572067/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-243046087/312500000) := sin_encl2 _ (5511/1024) (iadd (-3952705419/5000000000) (-243046087/312500000) (imul_py (-7841649779/10000000000) (-7841235843/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-63761059/10000000000) (63761059/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3143048059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-243046087/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (111608663/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (72464291/625000000) := imul_nn (111608663/1000000000) (72464291/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-291620099/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-17716057/125000000) := imul_px (-291620099/2000000000) (-17716057/125000000) hp22 hs22 (by norm_num)
  have hS22 : (-1289453849/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-422338013/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-319171819/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-689346737/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp454 rp455 h1 h2
  have hx23r : (44738799219971607311/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179039855223821613747/4096000000000000000) := imul_nn (44738799219971607311/1024000000000000000) (179039855223821613747/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3141071/524288) (3151921/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12291/2048) (5425/524288) (by norm_num) hx23
  have hc23r : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9634552143/10000000000) := cos_encl2 _ (12291/2048) (isub (9576504747/10000000000) (9634552143/10000000000) (imul_nn (4802635663/5000000000) (2401446391/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-28766579/10000000000) (28766579/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2680543581/10000000000) := sin_encl2 _ (12291/2048) (iadd (-1439740789/5000000000) (-2680543581/10000000000) (imul_py (-556017399/2000000000) (-694984541/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-99394583/10000000000) (99394583/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9634552143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2680543581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (106432073/625000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (867175481/5000000000) := imul_nn (106432073/625000000) (867175481/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-518346009/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-119164901/2500000000) := imul_px (-518346009/10000000000) (-119164901/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (413459319/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1312012949/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-132137819/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1166006341/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-148626467/2500000000) (-92866839/5000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-29473443761/10000000000) (-4061807001/2500000000) hT hI23 (by norm_num)
  have e3 := icmul (2447937679/625000000) (19945036063/5000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1819810647/2000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (5864277611/2500000000) := iadd (1819810647/2000000000) (5864277611/2500000000) (iadd (-30067949629/10000000000) (-8216480841/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5761176067/10000000000) (18290344581/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (52379191/1000000000) (239499797/2500000000) hM hI23 (by norm_num)
  have f3 := icmul (-11921958207/10000000000) (-2740792723/2500000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (15766347771/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (14844255439/5000000000) := isub (15766347771/10000000000) (14844255439/5000000000) (isub (4803176879/10000000000) (17766552671/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-39293889/500000000) (-191245131/2500000000) hM hr23 (by norm_num)
  have u2 := imul_px (-3613046321/5000000000) (-6641814023/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-4005985211/5000000000) (-7406794547/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (949141271/400000000) (4835604213/2000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (214124431/10000000000) (14679721/625000000) hM hi23 (by norm_num)
  have hYI := isub (23493656239/10000000000) (11981948317/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-972959797681/5000000000) (-77761723423/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (816450119/625000000) (14158496857/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-16874537611/500000000) (-165526828479/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-366950017/5000000000) (-38916879/625000000) hwi hi23 (by norm_num)
  have hZ := iadd (-169112326127/5000000000) (-165838163511/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2224549853/10000000000) (491116053/2000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (23166170183/2500000000) (10086596561/1000000000) hw hi23 (by norm_num)
  have hZI := isub (-98641415757/10000000000) (-90209100467/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11576998869/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (26261369833/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (171350151/500000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (17614838193/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11576998869/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (171350151/500000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (35/64) (141/256) (57101/4096) (94379/524288) (11576998869/10000000000) (171350151/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

end RB2_H_c44
end EM

#print axioms EM.RB2_H_c44.tile0
#print axioms EM.RB2_H_c44.tile1
#print axioms EM.RB2_H_c44.tile2
#print axioms EM.RB2_H_c44.tile3
#print axioms EM.RB2_H_c44.tile4
#print axioms EM.RB2_H_c44.tile5
#print axioms EM.RB2_H_c44.tile6
#print axioms EM.RB2_H_c44.tile7
#print axioms EM.RB2_H_c44.tile8
#print axioms EM.RB2_H_c44.tile9
